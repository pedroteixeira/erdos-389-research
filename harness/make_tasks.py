"""Turn already-proved theorems of formal-conjectures into eval tasks.

For each (file, theorem): copy the file up to the end of that theorem, replace its
proof with `sorry`, and write tasks/eval/<stem>.lean; the original proof goes to
tasks/eval/ref/<stem>.lean (never shown to the model). `--self-test` runs each
reference proof through the same checker the model faces: a task whose own
reference fails is broken, not hard.

    python harness/make_tasks.py --sample 18 --seed 389 --self-test
"""

from __future__ import annotations

import argparse
import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from prove import LEAN_PROJECT, ROOT, Task, check  # noqa: E402

EVAL = ROOT / "tasks" / "eval"
DECL = re.compile(
    r"@\[category ([^\]]*)\]\s*\n(?P<kw>theorem|lemma) ([\w.«»']+)(.*?):=\s*by\b",
    flags=re.S,
)


def decl_end(src: str, start: int) -> int:
    """End of the declaration whose proof starts at `start`: the first line that is
    not indented after a blank line (or a new top-level command)."""
    m = re.compile(r"\n(?=(?:/--|@\[|theorem |lemma |def |end |namespace |section |open |#|\n\S))").search(src, start)
    return m.start() if m else len(src)


def fc_source() -> Path:
    """The formal-conjectures source checkout: the compilation workspace itself (standalone
    setup) or, in a shared workspace, its package copy under .lake/packages (codex review)."""
    for d in (LEAN_PROJECT, LEAN_PROJECT / ".lake" / "packages" / "formal_conjectures"):
        if (d / "FormalConjectures" / "ErdosProblems").is_dir():
            return d
    raise SystemExit(f"formal-conjectures sources not found under {LEAN_PROJECT} "
                     "(nor its .lake/packages/formal_conjectures); run `just setup`")


def candidates() -> list[dict]:
    out = []
    for f in sorted((fc_source() / "FormalConjectures" / "ErdosProblems").glob("*.lean")):
        src = f.read_text()
        for m in DECL.finditer(src):
            end = decl_end(src, m.end())
            proof = src[m.end():end]
            if "sorry" in proof or "«" in m.group(3):
                continue
            lines = [l for l in proof.strip().splitlines() if l.strip()]
            out.append({
                "file": f, "name": m.group(3), "category": m.group(1).split(",")[0].strip(),
                "decl_start": m.start("kw"), "proof_start": m.end(), "end": end,
                "proof_lines": max(1, len(lines)), "src": src,
            })
    return out


def write_task(c: dict) -> tuple[Path, Path]:
    src = c["src"]
    stem = f"{c['file'].stem}-{c['name'].replace('.', '_')}"
    head = (
        f"-- @theorem: {c['name']}\n"
        f"-- @source: formal-conjectures FormalConjectures/ErdosProblems/{c['file'].name}\n"
        f"-- @category: {c['category']}\n"
        f"-- @proof_lines: {c['proof_lines']}\n"
    )
    task = head + src[: c["proof_start"]] + " sorry\n"
    # the reference block, as a model would send it: the theorem from `theorem` on
    ref = src[c["decl_start"]: c["end"]].strip() + "\n"
    (EVAL / "ref").mkdir(parents=True, exist_ok=True)
    t, r = EVAL / f"{stem}.lean", EVAL / "ref" / f"{stem}.lean"
    t.write_text(task)
    r.write_text(ref)
    return t, r


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sample", type=int, default=18)
    ap.add_argument("--seed", type=int, default=389)
    ap.add_argument("--include", nargs="*", default=["389:erdos_389.variants.mehta_four"])
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()

    cs = [c for c in candidates() if c["category"] != "API"]
    rng = random.Random(a.seed)
    # stratify by proof length so the eval isn't all one-liners
    buckets = {"short (1-3)": [c for c in cs if c["proof_lines"] <= 3],
               "medium (4-10)": [c for c in cs if 4 <= c["proof_lines"] <= 10],
               "long (11-30)": [c for c in cs if 11 <= c["proof_lines"] <= 30]}
    picked = []
    for name, b in buckets.items():
        picked += rng.sample(b, min(len(b), a.sample // len(buckets)))
        print(f"{name}: {len(b)} candidates")
    for inc in a.include:
        stem, name = inc.split(":")
        picked += [c for c in cs if c["file"].stem == stem and c["name"] == name
                   and c not in picked]

    ok = 0
    for c in picked:
        t, r = write_task(c)
        line = f"{t.stem} [{c['category']}, {c['proof_lines']} lines]"
        if a.self_test:
            v, _ = check(Task.load(t), r.read_text())
            ok += v.ok
            if not v.ok:  # broken task (e.g. the reference itself rests on a sorry): drop it
                t.unlink(); r.unlink()
            line += f": reference {'passes' if v.ok else 'FAILS — ' + v.reason} ({v.seconds:.0f}s)"
            if not v.ok:
                line += "\n    " + v.lean_output[:600].replace("\n", "\n    ")
        print(line, flush=True)
    if a.self_test:
        print(f"\n{ok}/{len(picked)} references pass the checker")


if __name__ == "__main__":
    main()
