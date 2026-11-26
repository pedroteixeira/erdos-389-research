"""docs/erdos-389-for-everyone.md -> .pdf (pandoc -> Typst), with a title block.

The Markdown stays the source (GitHub renders it); its first three blocks (title,
subtitle, byline) become the PDF's title block.

    python3 scripts/build-docs.py
"""
import re
import subprocess
from pathlib import Path

DOCS = Path(__file__).resolve().parent.parent / "docs"
SRC = DOCS / "erdos-389-for-everyone.md"

md = SRC.read_text()
blocks = md.split("\n\n")
title = blocks[0].lstrip("# ").strip()
subtitle = blocks[1].strip().strip("*").replace("\n", " ")
m = re.match(r"\*\*(.+?)\*\* · (.+)", blocks[2].strip())
author, date = m.group(1), m.group(2)
body = "\n\n".join(blocks[3:])

typ_body = subprocess.run(
    ["pandoc", "-f", "gfm+tex_math_dollars", "-t", "typst"],
    input=body, capture_output=True, text=True, check=True,
).stdout


def esc(s: str) -> str:
    return s.replace("#", "\\#").replace("$", "\\$")


header = f"""#set document(title: "{esc(title)}", author: "{author}")
#set page(paper: "a4", margin: (x: 2.4cm, y: 2.4cm), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.65em)
#show heading: set block(above: 1.4em, below: 0.7em)
#show link: set text(fill: rgb("#1a4d8f"))
#let horizontalrule = line(length: 100%, stroke: 0.4pt)

#align(center)[
  #set par(justify: false)
  #text(size: 17pt, weight: "bold")[{esc(title).replace(": ", ": \\\n  ", 1)}]
  #v(0.4em)
  #text(size: 10.5pt, style: "italic")[{esc(subtitle)}]
  #v(0.8em)
  {author} \\
  #text(size: 9.5pt)[{date}]
]
#v(0.6em)
#line(length: 100%, stroke: 0.4pt)
#v(0.4em)

"""
# the Typst snap can only read files under $HOME, so build next to the source
tmp = DOCS / "_build.typ"
tmp.write_text(header + typ_body)
try:
    subprocess.run(["typst", "compile", str(tmp), str(SRC.with_suffix(".pdf"))], check=True)
finally:
    tmp.unlink(missing_ok=True)
print("wrote", SRC.with_suffix(".pdf").relative_to(DOCS.parent))
