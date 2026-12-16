"""Run with Python 3, XeLaTeX and pdftocairo to refresh the README equations.

The SVGs contain glyph outlines, so tall delimiters do not require a math
font on the reader's device. Each page is named by a comment in formulas.tex.
"""
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
source = here / "formulas.tex"
names = re.findall(r"^% ([a-z-]+\.svg)$", source.read_text(encoding="utf-8"), re.M)
style = """<style>
svg { color: #1f2328; }
@media (prefers-color-scheme: dark) { svg { color: #f0f6fc; } }
</style>"""

with TemporaryDirectory() as tmp:
    run(["xelatex", "-halt-on-error", "-interaction=nonstopmode", str(source)],
        cwd=tmp, check=True)
    for page, name in enumerate(names, 1):
        output = Path(tmp) / name
        run(["pdftocairo", "-svg", "-f", str(page), "-l", str(page),
             "formulas.pdf", name], cwd=tmp, check=True)
        svg = output.read_text(encoding="utf-8")
        svg = svg.replace("<defs>", style + "\n<defs>", 1)
        svg = svg.replace("rgb(0%, 0%, 0%)", "currentColor")
        # Give the standalone image a 17 px em while retaining its viewBox.
        svg = re.sub(r'(width|height)="([\d.]+)"',
                     lambda m: f'{m[1]}="{round(float(m[2]) * 17 / 12, 2)}"',
                     svg, count=2)
        (here / name).write_text(svg, encoding="utf-8")
