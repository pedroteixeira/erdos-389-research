"""Re-run every accepted proof in the given logs through the *current* checker.

Proofs are accepted by whatever checker version ran at the time; after the checker
gets stricter, this re-verifies the old successes.

    python3 harness/recheck.py runs/*.jsonl
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from prove import ROOT, Task, check, extract_lean  # noqa: E402


def main() -> None:
    args = sys.argv[1:]
    timeout = None
    if args[:1] == ["--timeout"]:
        timeout, args = int(args[1]), args[2:]
    ok = bad = 0
    for log in args:
        for line in Path(log).read_text().splitlines():
            r = json.loads(line)
            if not r["ok"]:
                continue
            task = Task.load(ROOT / r["task"])
            if timeout:  # re-evaluating native_decide axioms roughly doubles Lean time
                task.timeout = timeout
            v, _ = check(task, extract_lean(r["response"]) or "")
            ok += v.ok
            bad += not v.ok
            print(f"{'ok  ' if v.ok else 'FAIL'} {Path(log).stem} {task.path.stem}: {v.reason} "
                  f"({v.seconds:.0f}s)", flush=True)
    print(f"\n{ok}/{ok + bad} accepted proofs still pass the current checker")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
