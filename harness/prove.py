"""Claude proposes a Lean proof, Lean checks it, the loop retries with the errors.

One task = one Lean file with exactly one `sorry` (the theorem to prove) plus a
YAML-ish header in comments (see tasks/README.md). Every attempt is appended to
runs/<run-id>.jsonl: prompt, response, Lean output, verdict, wall time, tokens,
cost at list price.

Backend: the `claude` CLI in print mode (`claude -p --tools ""` with our own
system prompt), so calls go through the logged-in Claude account and each call
reports tokens and a list-price cost estimate. The calls run on the Claude
subscription (API-key variables are stripped from the child's environment); the
"cost" in the log is what the same tokens would cost on the API, kept as a metric.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# Lean project the tasks are compiled in: any workspace that has formal-conjectures (and
# so Mathlib) as a package. Default: the checkout made by scripts/setup.sh; a monorepo can
# point MATHLEAN_LEAN_PROJECT at its own shared workspace instead.
LEAN_PROJECT = Path(os.environ.get("MATHLEAN_LEAN_PROJECT", ROOT / "external" / "formal-conjectures"))
SCRATCH = LEAN_PROJECT / "MathLeanScratch"
RUNS = ROOT / "runs"
ELAN_BIN = Path.home() / ".elan" / "bin"

ALLOWED_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    # native_decide: trusts the compiler, accepted by formal-conjectures
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
}

# Lean >= 4.2x: each native_decide / `decide +native` call adds an auxiliary axiom
# `<decl>._native.native_decide.ax_<i>_<j>` (the proof trusts the compiler).
NATIVE_AX = re.compile(r"\._native\.[\w.]*ax_\d+(_\d+)*$")

# Tokens the model's text may not contain: holes, new axioms, swapping compiled
# code under native_decide, new syntax/notation/instances that could change how
# the statement elaborates, and scope commands that would move the target out of
# its namespace. (The statement itself always comes from the task, and a copy
# elaborated *before* the helpers is checked against it — see `assemble`.)
FORBIDDEN = re.compile(
    r"\b(sorry\w*|admit|axiom|implemented_by|extern|unsafe|notation|infix|infixl|infixr|"
    r"prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|instance|attribute|"
    r"namespace|section|import|initialize|builtin_initialize|set_option\s+debug|"
    # meta code could add declarations/axioms directly (e.g. one named like a
    # native_decide auxiliary axiom), and `#` commands could print fake reports
    r"run_cmd|run_tac|run_elab|run_meta|__mathlean_ref|mathleanFinalCheck|"
    # code that runs while Lean elaborates (codex review): could print and exit
    r"by_elab|simproc|dsimproc|builtin_\w+|declare_\w+|register_\w+|IO|unsafeIO|unsafeBaseIO|meta)\b"
    r"|^\s*end\b|#[a-z_]+",
    flags=re.M,
)

# `@[...]` may only use these attributes; others (`@[command_elab]`, `@[tactic]`,
# `@[init]`, `@[implemented_by]`, ...) register code or change evaluation.
# Only attributes that register no executable code (`@[norm_num]` registers a MetaM
# extension that would run inside the checking process: codex review).
ALLOWED_ATTRS = {"simp", "reducible", "irreducible", "semireducible", "inline", "noinline",
                 "specialize", "local", "csimp", "ext"}

REF = "__mathlean_ref"

# Trusted Lean appended after the target (never model text). A genuine native_decide
# auxiliary axiom states `b = true` for the Bool it computed; re-evaluate every such
# axiom the target depends on, so one forged under a `._native.` name (e.g. stating
# False, or `decide False = true`) fails even if it got past the token filter.
NATIVE_RECHECK = """
-- Every global name is root-qualified: model helpers live in the task's namespace and
-- could otherwise shadow, e.g., `collectAxioms` with a stub (codex review).
def _root_.mathleanFinalCheck (id : _root_.Lean.Syntax.Ident) (nonce : _root_.String) :
    _root_.Lean.Elab.Command.CommandElabM _root_.Unit := do
  let n ← _root_.Lean.Elab.Command.liftCoreM <|
    _root_.Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let env ← _root_.Lean.MonadEnv.getEnv
  let axs ← _root_.Lean.collectAxioms n
  for ax in axs do
    unless (_root_.Lean.Name.toString ax |>.splitOn "._native.").length > 1 do continue
    let some info := _root_.Lean.Environment.find? env ax
      | _root_.Lean.throwError m!"mathlean: unknown axiom {ax}"
    let some (_, lhs, rhs) := _root_.Lean.Expr.eq? (_root_.Lean.ConstantInfo.type info)
      | _root_.Lean.throwError m!"mathlean: native axiom {ax} is not `b = true`"
    unless _root_.Lean.Expr.isConstOf rhs ``_root_.Bool.true do
      _root_.Lean.throwError m!"mathlean: native axiom {ax} is not `b = true`"
    let v ← _root_.Lean.Elab.Command.liftTermElabM <|
      unsafe _root_.Lean.Meta.evalExpr _root_.Bool (_root_.Lean.mkConst ``_root_.Bool) lhs
    unless v do _root_.Lean.throwError m!"mathlean: native axiom {ax} evaluates to false"
  _root_.IO.println s!"MATHLEAN-{nonce} {n} axioms: {axs.toList}"

run_cmd _root_.mathleanFinalCheck (_root_.Lean.mkIdent `@@NAME@@) "@@NONCE@@"
"""

SYSTEM_PROMPT = """You are an expert in Lean 4 and Mathlib, writing machine-checked proofs.
Toolchain: Lean {lean_version} with the Mathlib version pinned by google-deepmind/formal-conjectures.

You get a Lean file whose target theorem has the proof `sorry`. Reply with a single
```lean code block holding: optional helper definitions/lemmas, then the target theorem
with its name and statement copied exactly, then your proof. Nothing else goes in the
block: no imports, no `namespace`/`section`/`end`, no copy of the rest of the file —
the checker splices your block into the file at the target's position.

Rules (the checker enforces them; breaking one fails the attempt):
- No `sorry`, `admit`, `axiom`, `implemented_by`, `extern`, `unsafe`, `instance`,
  `attribute`, no new notation/macro/syntax, no `#` commands. These words are rejected
  anywhere in the block, comments and strings included.
- Helpers live in their own section, so an `open` there doesn't reach the theorem: use
  qualified names or `open Foo in` inside the proof.
- `decide`, `native_decide`, `norm_num`, `omega`, `interval_cases`, `simp`, `positivity`
  and the rest of Mathlib are all fine. The checker runs the file with a time limit of
  {timeout}s, so prefer proofs whose computation fits in that.
Outside the code block, at most three short sentences on the idea."""


@dataclass
class Task:
    path: Path
    theorem: str  # name as written in the file (resolved in the file's namespace)
    source: str
    prefix: str  # file text before the target declaration
    rest: str  # binders + type of the target, between the name and `:=`
    hints: str = ""
    timeout: int = 600

    @classmethod
    def load(cls, path: Path) -> "Task":
        src = path.read_text()
        meta = dict(re.findall(r"^-- @(\w+):[ \t]*(.+)$", src, flags=re.M))
        if "theorem" not in meta:
            raise SystemExit(f"{path}: missing '-- @theorem: <name>' header")
        name = meta["theorem"].strip()
        m = re.search(
            rf"(?:theorem|lemma)\s+{re.escape(name)}(?![\w.'])(.*?):=\s*by\s+sorry\b",
            src, flags=re.S,
        )
        if not m:
            raise SystemExit(f"{path}: can't find `theorem {name} ... := by sorry`")
        return cls(
            path=path, theorem=name, source=src, prefix=src[: m.start()], rest=m.group(1),
            hints=meta.get("hints", "").strip(), timeout=int(meta.get("timeout", 600)),
        )


def norm(s: str) -> str:
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return re.sub(r"\s+", " ", s).strip()


@dataclass
class Verdict:
    ok: bool
    reason: str
    lean_output: str = ""
    seconds: float = 0.0
    axioms: list[str] = field(default_factory=list)


def lean_version() -> str:
    return (LEAN_PROJECT / "lean-toolchain").read_text().strip().split(":")[-1]


def extract_lean(text: str) -> str | None:
    blocks = re.findall(r"```lean4?[^\n]*\n(.*?)```", text, flags=re.S)
    return max(blocks, key=len) if blocks else None


def split_block(task: Task, block: str) -> tuple[str, str] | str:
    """(helpers, proof) from the model's block, or an error message."""
    m = re.search(rf"(?:theorem|lemma)\s+{re.escape(task.theorem)}(?![\w.'])", block)
    if not m:
        return f"target `theorem {task.theorem}` not found in the block"
    helpers, after = block[: m.start()], block[m.end():]
    want = norm(task.rest)
    for d in re.finditer(r":=", after):
        if norm(after[: d.start()]) == want:
            return helpers, after[d.end():]
    return "theorem statement differs from the task's"


def assemble(task: Task, helpers: str, proof: str, nonce: str = "") -> str:
    """Task prefix + reference copy of the statement (elaborated before any model text)
    + helpers in their own section + target with the task's statement and the model's
    proof + a check that the target proves the reference statement."""
    return (
        task.prefix.rstrip() + f"\ntheorem {REF}{task.rest}:= by sorry\n\n"
        "section MathLeanHelpers\n" + helpers.strip() + "\nend MathLeanHelpers\n\n"
        f"theorem {task.theorem}{task.rest}:={proof.rstrip()}\n\n"
        f"example : type_of% @{REF} := @{task.theorem}\n"
        + NATIVE_RECHECK.replace("@@NAME@@", task.theorem).replace("@@NONCE@@", nonce)
    )


def run_lean(code: str, timeout: int) -> tuple[int | None, str, float]:
    SCRATCH.mkdir(exist_ok=True)
    f = SCRATCH / f"A{uuid.uuid4().hex[:10]}.lean"
    f.write_text(code)
    env = {**os.environ, "PATH": f"{ELAN_BIN}:{os.environ['PATH']}"}
    t0 = time.monotonic()
    try:
        p = subprocess.run(
            ["lake", "env", "lean", str(f.relative_to(LEAN_PROJECT))],
            cwd=LEAN_PROJECT, env=env, capture_output=True, text=True, timeout=timeout,
        )
        return p.returncode, p.stdout + p.stderr, time.monotonic() - t0
    except subprocess.TimeoutExpired:
        return None, "", time.monotonic() - t0
    finally:
        f.unlink(missing_ok=True)


def check(task: Task, block: str, *, token_filter: bool = True) -> tuple[Verdict, str]:
    """Verdict plus the assembled file (empty if it never got that far).
    `token_filter=False` is only for tests of the Lean-level guards behind it."""
    # Scan the raw text: stripping comments first can be fooled by a comment
    # opener inside a string literal ("/-") hiding a real declaration (codex review).
    if token_filter and (m := FORBIDDEN.search(block)):
        return Verdict(False, f"forbidden token: {m.group(0).strip()}"), ""
    if token_filter:
        for attrs in re.findall(r"@\[(.*?)\]", block, flags=re.S):
            for a in attrs.split(","):
                words = a.split()
                if words and words[0] == "local":
                    words = words[1:]
                if not words or words[0] not in ALLOWED_ATTRS:
                    return Verdict(False, f"attribute not allowed: @[{attrs.strip()}]"), ""
    parts = split_block(task, block)
    if isinstance(parts, str):
        return Verdict(False, parts), ""
    nonce = uuid.uuid4().hex
    code = assemble(task, *parts, nonce=nonce)
    rc, out, secs = run_lean(code, task.timeout)
    if rc is None:
        return Verdict(False, f"timeout after {task.timeout}s", seconds=secs), code
    # Only report errors; the task prefix may carry warnings (e.g. open conjectures' sorry)
    errors = "\n".join(
        b for b in re.split(r"\n(?=\S+:\d+:\d+: )", out) if re.match(r"\S+:\d+:\d+: error", b)
    )
    # The report comes from trusted Lean at the end of the file and carries a nonce
    # drawn for this check only: model code that prints a fake report and exits
    # early (e.g. from elaboration-time code) can neither reach it nor guess it.
    m = re.search(rf"^MATHLEAN-{nonce} (\S+) axioms: \[(.*?)\]$", out, flags=re.M | re.S)
    if m and not (m.group(1) == task.theorem or m.group(1).endswith("." + task.theorem)):
        m = None
    axioms = [a.strip() for a in m.group(2).split(",") if a.strip()] if m else []
    if rc != 0 or errors:
        return Verdict(False, "lean error", errors or out, secs, axioms), code
    if not m:
        return Verdict(False, "no final report from the trusted check", out, secs), code
    declared = {task.theorem.split(".")[-1]} | {
        n.split(".")[-1] for n in re.findall(r"\b(?:theorem|lemma|def|abbrev)\s+([\w.']+)", parts[0])}
    bad = [a for a in axioms if a not in ALLOWED_AXIOMS
           and not (NATIVE_AX.search(a) and NATIVE_AX.sub("", a).split(".")[-1] in declared)]
    if bad:
        return Verdict(False, f"disallowed axioms: {bad}", out, secs, axioms), code
    return Verdict(True, "ok", "", secs, axioms), code


# Run on the logged-in Claude subscription, never on per-token API billing: with an
# API key or auth token in the environment the CLI would bill that instead.
SUBSCRIPTION_ENV = {k: v for k, v in os.environ.items()
                    if k not in ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "ANTHROPIC_BASE_URL")}
# --max-budget-usd is only checked between turns, so a single answer can still
# run away (one attempt thought for 14 min / $2.6); cap the answer itself.
SUBSCRIPTION_ENV["CLAUDE_CODE_MAX_OUTPUT_TOKENS"] = os.environ.get("MATHLEAN_MAX_OUTPUT_TOKENS", "32000")


def call_model(system: str, prompt: str, model: str, effort: str, timeout: int,
               max_call_cost: float = 1.0) -> dict:
    t0 = time.monotonic()
    cmd = [
        "claude", "-p", prompt,
        "--model", model,
        "--effort", effort,
        "--output-format", "json",
        "--tools", "",
        "--system-prompt", system,
        "--setting-sources", "",
        "--strict-mcp-config",
        "--no-session-persistence",
        # checked between turns only; CLAUDE_CODE_MAX_OUTPUT_TOKENS bounds one answer
        "--max-budget-usd", f"{max_call_cost:.2f}",
    ]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                           cwd="/tmp", env=SUBSCRIPTION_ENV)
    except subprocess.TimeoutExpired:
        # cost unknown (the CLI was killed before reporting); recorded as 0
        return {"text": "", "error": f"model call timed out after {timeout}s",
                "seconds": time.monotonic() - t0, "cost_usd": 0.0, "usage": {}}
    secs = time.monotonic() - t0
    try:
        d = json.loads(p.stdout)
    except json.JSONDecodeError:
        return {"text": "", "error": (p.stdout + p.stderr)[-2000:], "seconds": secs,
                "cost_usd": 0.0, "usage": {}}
    u = d.get("usage") or {}
    return {
        "text": d.get("result") or "",
        "error": d.get("is_error") and (d.get("result") or "error"),
        "seconds": secs,
        "cost_usd": d.get("total_cost_usd") or 0.0,
        "usage": {
            "input": u.get("input_tokens", 0),
            "cache_write": u.get("cache_creation_input_tokens", 0),
            "cache_read": u.get("cache_read_input_tokens", 0),
            "output": u.get("output_tokens", 0),
            "thinking": (u.get("output_tokens_details") or {}).get("thinking_tokens", 0),
        },
    }


def line_of(code: str, needle: str) -> int:
    i = code.find(needle)
    return code.count("\n", 0, i) + 1 if i >= 0 else 0


def build_prompt(task: Task, history: list[tuple[str, Verdict, str]]) -> str:
    parts = ["Prove the target theorem `" + task.theorem + "` in this file:\n\n```lean\n"
             + task.source.strip() + "\n```"]
    if task.hints:
        parts.append("Hints: " + task.hints)
    if history:
        block, v, full = history[-1]
        out = v.lean_output.strip()
        if len(out) > 6000:
            out = out[:3000] + "\n…\n" + out[-3000:]
        where = ""
        if full:
            where = (f" Line numbers refer to the assembled file: your helpers start at line "
                     f"{line_of(full, 'section MathLeanHelpers') + 1}, the target theorem at line "
                     f"{line_of(full, 'theorem ' + task.theorem)}.")
        parts.append(
            f"Attempt {len(history)} failed ({v.reason}). Your previous block:\n\n```lean\n"
            + block.strip() + "\n```\n\nChecker output:" + where + "\n```\n"
            + (out or v.reason) + "\n```\nFix it and reply with the corrected block."
        )
        if len(history) > 1:
            earlier = "; ".join(f"#{i+1}: {h[1].reason}" for i, h in enumerate(history[:-1]))
            parts.append("Earlier attempts: " + earlier)
    return "\n\n".join(parts)


def prove(task: Task, *, model: str, effort: str, max_attempts: int, max_cost: float,
          max_call_cost: float,
          run_id: str, log: Path, out_dir: Path | None) -> dict:
    system = SYSTEM_PROMPT.format(lean_version=lean_version(), timeout=task.timeout)
    history: list[tuple[str, Verdict, str]] = []
    spent = 0.0
    for attempt in range(1, max_attempts + 1):
        if spent >= max_cost:
            break
        prompt = build_prompt(task, history)
        r = call_model(system, prompt, model, effort, timeout=1800,
                       max_call_cost=min(max_call_cost, max_cost - spent))
        spent += r["cost_usd"]
        code = extract_lean(r["text"])
        v, full = check(task, code) if code else (Verdict(False, r["error"] or "no lean code block"), "")
        rec = {
            "run": run_id, "task": str(task.path.relative_to(ROOT)), "theorem": task.theorem,
            "attempt": attempt, "model": model, "effort": effort,
            "prompt_sha": hashlib.sha256((system + prompt).encode()).hexdigest()[:12],
            "prompt": prompt, "response": r["text"], "ok": v.ok, "reason": v.reason,
            "lean_output": v.lean_output[-8000:], "axioms": v.axioms,
            "model_seconds": round(r["seconds"], 1), "lean_seconds": round(v.seconds, 1),
            "usage": r["usage"], "cost_usd": round(r["cost_usd"], 4),
            "ts": time.strftime("%Y-%m-%dT%H:%M:%S"),
        }
        with log.open("a") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(f"  {task.path.stem} #{attempt}: {v.reason} "
              f"(model {r['seconds']:.0f}s, lean {v.seconds:.0f}s, ${r['cost_usd']:.3f})",
              flush=True)
        if v.ok:
            if out_dir:
                out_dir.mkdir(parents=True, exist_ok=True)
                (out_dir / task.path.name).write_text(full)
            return {"ok": True, "attempts": attempt, "cost_usd": spent}
        history.append((code or r["text"], v, full))
    return {"ok": False, "attempts": len(history), "cost_usd": spent}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("tasks", nargs="+", type=Path, help="task .lean files")
    ap.add_argument("--model", default="claude-opus-5-5")
    ap.add_argument("--effort", default="high")
    ap.add_argument("--max-attempts", type=int, default=4)
    ap.add_argument("--max-cost", type=float, default=3.0, help="USD per task (list price)")
    ap.add_argument("--max-call-cost", type=float, default=1.0, help="USD per model call")
    ap.add_argument("--budget", type=float, default=20.0, help="USD for the whole run")
    ap.add_argument("--label", default="")
    ap.add_argument("--out", type=Path, help="write verified proofs here")
    a = ap.parse_args()

    RUNS.mkdir(exist_ok=True)
    run_id = time.strftime("%Y%m%d-%H%M%S") + (f"-{a.label}" if a.label else "")
    log = RUNS / f"{run_id}.jsonl"
    total, results = 0.0, []
    for path in a.tasks:
        if total >= a.budget:
            print(f"budget ${a.budget} reached, stopping")
            break
        task = Task.load(path.resolve())
        res = prove(task, model=a.model, effort=a.effort, max_attempts=a.max_attempts,
                    max_cost=min(a.max_cost, a.budget - total), max_call_cost=a.max_call_cost, run_id=run_id, log=log,
                    out_dir=a.out)
        total += res["cost_usd"]
        results.append((path.stem, res))
    solved = sum(r["ok"] for _, r in results)
    print(f"\n{run_id}: {solved}/{len(results)} proved, ${total:.2f} — log {log.relative_to(ROOT)}")
    for name, r in results:
        print(f"  {'✓' if r['ok'] else '✗'} {name}: {r['attempts']} attempt(s), ${r['cost_usd']:.3f}")
    sys.exit(0 if solved == len(results) else 1)


if __name__ == "__main__":
    main()
