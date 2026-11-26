"""Summarize harness runs (runs/*.jsonl) as a Markdown table.

    python harness/report.py runs/<run>.jsonl [...]
"""

from __future__ import annotations

import json
import sys
from collections import defaultdict
from pathlib import Path


def summarize(path: Path) -> str:
    rows = [json.loads(l) for l in path.read_text().splitlines() if l.strip()]
    by_task: dict[str, list[dict]] = defaultdict(list)
    for r in rows:
        by_task[r["task"]].append(r)

    lines = [f"### {path.stem}", "",
             "| task | proved | attempts | model s | lean s | output tok | list-price $ | failures |",
             "|---|---|---|---|---|---|---|---|"]
    n = solved = first = 0
    tot_cost = tot_model = tot_out = 0.0
    for task, rs in by_task.items():
        rs.sort(key=lambda r: r["attempt"])
        ok = any(r["ok"] for r in rs)
        n += 1
        solved += ok
        first += rs[0]["ok"]
        cost = sum(r["cost_usd"] for r in rs)
        msecs = sum(r["model_seconds"] for r in rs)
        lsecs = sum(r["lean_seconds"] for r in rs)
        out = sum(r["usage"].get("output", 0) for r in rs)
        tot_cost += cost
        tot_model += msecs
        tot_out += out
        fails = ", ".join(sorted({r["reason"] for r in rs if not r["ok"]})) or "—"
        lines.append(f"| {Path(task).stem} | {'✓' if ok else '✗'} | {len(rs)} | {msecs:.0f} | "
                     f"{lsecs:.0f} | {out} | {cost:.3f} | {fails} |")
    m = rows[0] if rows else {}
    lines += ["", f"**{solved}/{n} proved** (pass@1 {first}/{n}) · model {m.get('model')} "
              f"effort {m.get('effort')} · {tot_model/60:.1f} min of model time · "
              f"{int(tot_out)} output tokens · ${tot_cost:.2f} at API list price "
              "(run on the Claude subscription)", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    print("\n".join(summarize(Path(p)) for p in sys.argv[1:]))
