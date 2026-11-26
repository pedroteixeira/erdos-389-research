"""Run every eval task's reference proof through the current checker (no model calls)."""
import sys
from pathlib import Path
sys.path.insert(0, 'harness')
from prove import Task, check, ROOT
ok = 0
tasks = sorted((ROOT / 'tasks' / 'eval').glob('*.lean'))
for t in tasks:
    v, _ = check(Task.load(t), (ROOT / 'tasks' / 'eval' / 'ref' / t.name).read_text())
    ok += v.ok
    print(f"{'ok  ' if v.ok else 'FAIL'} {t.stem}: {v.reason} ({v.seconds:.0f}s)", flush=True)
print(f"\n{ok}/{len(tasks)} reference proofs pass the current checker")
