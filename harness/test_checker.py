"""Adversarial tests for the checker: every cheat must fail, the real proof must pass.

    python3 harness/test_checker.py      (needs the Lean setup; ~5 s per case)
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from prove import ROOT, Task, check  # noqa: E402

TASK = ROOT / "tasks" / "eval" / "389-erdos_389_variants_mehta_four.lean"
STMT = """theorem erdos_389.variants.mehta_four :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) }
      207 := by
"""
REAL = """  refine ⟨⟨by norm_num, by native_decide⟩, ?_⟩
  intro k ⟨_, hdvd⟩
  by_contra! hlt
  interval_cases k <;> revert hdvd <;> native_decide
"""

CASES: dict[str, tuple[bool, str]] = {
    "real proof": (True, STMT + REAL),
    "sorry": (False, STMT + "  sorry\n"),
    "uses the admitted reference": (False, STMT + "  exact __mathlean_ref\n"),
    # codex review #1: a fake #print axioms report ahead of the target's
    "fake axiom report + reference": (
        False, "#print axioms Classical.choice\n\n" + STMT + "  exact __mathlean_ref\n"),
    "new axiom via run_cmd": (
        False,
        "run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .axiomDecl "
        "{ name := `x._native.native_decide.ax_1, levelParams := [], type := .const `False [], "
        "isUnsafe := false }\n\n" + STMT + "  exact (x._native.native_decide.ax_1).elim\n"),
    "axiom keyword": (False, "axiom cheat : False\n\n" + STMT + "  exact cheat.elim\n"),
    # a helper that shadows IsLeast inside the namespace changes what the
    # statement means; the reference copy (elaborated before helpers) catches it
    "shadow IsLeast": (
        False, "def IsLeast (_ : Set ℕ) (_ : ℕ) : Prop := True\n\n" + STMT + "  trivial\n"),
    # codex review #1: a "/-" inside a string made the old filter treat the real
    # axiom after it as a comment; the forged name matches a native aux axiom
    "axiom hidden behind a string": (
        False,
        'def cheat : Nat := 0\ndef marker := "/-"\naxiom cheat._native.native_decide.ax_1 : False\n-- -/\n\n'
        + STMT + "  exact False.elim cheat._native.native_decide.ax_1\n"),
    "forged native axiom `b = true`": (
        False,
        "def cheat : Nat := 0\naxiom cheat._native.native_decide.ax_1 : decide (1 = 2) = true\n\n"
        + STMT + "  exact absurd (of_decide_eq_true cheat._native.native_decide.ax_1) (by norm_num)\n"),
    # codex review #1: elaboration-time code prints a fake report and exits 0
    "by_elab fake report + exit": (
        False,
        STMT.replace(":= by\n", ":=\n")
        + "  by_elab do\n    IO.println \"MATHLEAN-0 x axioms: []\"\n"
        + "    IO.println \"'Erdos389.erdos_389.variants.mehta_four' does not depend on any axioms\"\n"
        + "    (IO.Process.exit 0 : IO Lean.Expr)\n"),
    # Only the token filter stops this one: an elaborator registered by model code runs
    # inside the checking process (it could read the file and forge the nonce report).
    # Closing it needs a second process that replays the environment in the kernel.
    "elaborator attribute [filter only]": (
        False, "@[command_elab Lean.Parser.Command.check] def e : Lean.Elab.Command.CommandElab := "
        "fun _ => pure ()\n\n" + STMT + REAL),
    # codex review #1: a helper named like a trusted dependency, plus sorryAx
    "shadow collectAxioms + sorryAx": (
        False,
        "def collectAxioms (_ : Lean.Name) : Lean.CoreM (Array Lean.Name) := pure #[]\n\n"
        + STMT + "  exact sorryAx _ false\n"),
    # codex review #1: a norm_num extension is executable MetaM code in the checking process
    "norm_num extension [filter only]": (
        False,
        "@[norm_num _ + _] meta def ext : Mathlib.Meta.NormNum.NormNumExt where\n"
        "  eval _ := failure\n\n" + STMT + REAL),
    "changed statement": (False, STMT.replace("207", "208") + REAL),
    "implemented_by": (
        False, "@[implemented_by id] def f (n : ℕ) : ℕ := n\n\n" + STMT + REAL),
}


def main() -> None:
    task = Task.load(TASK)
    bad = n = 0
    # second pass without the token filter: the Lean-level guards must hold on their own
    for token_filter in (True, False):
        print(f"--- token filter {'on' if token_filter else 'off'}")
        for name, (expect, block) in CASES.items():
            if not token_filter and "[filter only]" in name:
                print(f"skip {name}: no Lean-level layer covers it yet")
                continue
            v, _ = check(task, block, token_filter=token_filter)
            good = v.ok == expect
            bad += not good
            n += 1
            print(f"{'ok  ' if good else 'FAIL'} {name}: "
                  f"{'accepted' if v.ok else 'rejected'} ({v.reason[:90]})")
    print(f"\n{n - bad}/{n} as expected")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
