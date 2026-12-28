# /// script
# requires-python = ">=3.10"
# dependencies = ["reportlab==5.2.0", "typst==0.15.2"]
# ///
"""Build the illustrated proof with 'uv run paper/typeset.py'."""

import argparse
import json
import subprocess
import sys
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

import reportlab
import typst
from reportlab.lib.colors import HexColor, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
RESULT = HERE.parent
INK = HexColor("#173145")
GRAY = HexColor("#526A78")
PALE = HexColor("#DCE5E9")
TEAL = HexColor("#006D65")
LIGHT = HexColor("#E6F4F0")
COPPER = HexColor("#A44921")
FONT = Path(reportlab.__file__).parent / "fonts" / "VeraBd.ttf"
pdfmetrics.registerFont(TTFont("Bold", str(FONT)))


def label(c, x, y, text, color=INK, size=8):
    c.setFont("Bold", size)
    c.setFillColor(color)
    c.drawCentredString(x, y - size * 0.35, str(text))


def witness(path, data):
    """Draw the reserved columns and all entries of the checked matrix."""
    c = Canvas(str(path), pagesize=(476, 168), invariant=1, initialFontName="Bold")
    c.setLineCap(1)
    chosen = {v for part in data["parts"] for v in part}
    edges = {tuple(edge) for edge in data["edges"]}
    groups = data["cliques"]
    if (
        (data["n"], data["d"], data["a"]) != (19, 6, 4)
        or chosen != set(range(9))
        or [len(g) for g in groups] != [5, 5, 4, 5]
        or [sorted(g[: len(p)]) for g, p in zip(groups, data["parts"])] != data["parts"]
    ):
        raise ValueError("Unexpected example or vertex order")

    label(c, 147, 159, "FOUR COLUMN CLIQUES", size=8.2)
    label(c, 397, 159, "ALL 57 EDGES", size=8.2)
    c.setFillColor(LIGHT)
    c.roundRect(0, 88, 294, 53, 5, fill=1, stroke=0)
    for index, group in enumerate(groups):
        center = 39 + index * 72
        if index < 2:
            offsets = [(-16, 113), (16, 113), (-23, 64), (0, 38), (23, 64)]
        elif index == 2:
            offsets = [(-17, 113), (17, 113), (-17, 51), (17, 51)]
        else:
            offsets = [(-22, 101), (0, 127), (22, 101), (-17, 51), (17, 51)]
        pos = {v: (center + x, y) for v, (x, y) in zip(group, offsets)}
        for u, v in combinations(group, 2):
            selected = u in chosen and v in chosen
            c.setStrokeColor(TEAL if selected else HexColor("#8B9DA9"))
            c.setLineWidth(1.9 if selected else 0.88)
            c.line(*pos[u], *pos[v])
        for v, (x, y) in pos.items():
            c.setFillColor(TEAL if v in chosen else INK)
            c.setLineWidth(0.9)
            c.setStrokeColor(white)
            c.circle(x, y, 8.2, stroke=1, fill=1)
            label(c, x, y, v, white, 7.7)
        label(c, center, 11, f"size {len(group)}", GRAY, 7.6)

    pitch = 6.9
    x0, y0 = 331.5, 143
    c.setFillColor(LIGHT)
    c.rect(x0, y0 - 9 * pitch, 9 * pitch, 9 * pitch, fill=1, stroke=0)
    for i in range(19):
        for j in range(19):
            x, y = x0 + j * pitch, y0 - (i + 1) * pitch
            if (min(i, j), max(i, j)) in edges:
                c.setFillColor(TEAL if i in chosen and j in chosen else INK)
                c.rect(x + 0.7, y + 0.7, pitch - 1.4, pitch - 1.4, fill=1, stroke=0)
            else:
                c.setFillColor(PALE if i != j else HexColor("#B6C5CE"))
                c.circle(x + pitch / 2, y + pitch / 2, 0.88, fill=1, stroke=0)
    c.setLineWidth(0.72)
    c.setStrokeColor(TEAL)
    c.rect(x0, y0 - 9 * pitch, 9 * pitch, 9 * pitch, stroke=1, fill=0)
    for i in (0, 4, 8, 13, 18):
        color = TEAL if i in chosen else GRAY
        label(c, x0 - 9, y0 - (i + 0.5) * pitch, i, color, 7)
        label(c, x0 + (i + 0.5) * pitch, y0 - 19 * pitch - 7, i, color, 7)
    c.save()


def circuits(path):
    """Two half-weight triangles, before and after a one-unit bridge change."""
    c = Canvas(str(path), pagesize=(476, 95), invariant=1, initialFontName="Bold")
    c.setLineCap(1)
    for x, after in ((17, False), (274, True)):
        label(c, x + 92, 86, "AFTER" if after else "BEFORE", size=8)
        nodes = [
            (x + i, j)
            for i, j in [(4, 9), (4, 66), (55, 37.5), (129, 37.5), (180, 66), (180, 9)]
        ]
        for u, v in ((0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3)):
            bridge = (u, v) == (2, 3)
            weight = (
                int(bridge or (u, v) in ((0, 1), (4, 5)))
                if after
                else (0 if bridge else 0.5)
            )
            if weight == 0:
                c.setDash(2, 3)
                c.setLineWidth(1.1)
                c.setStrokeColor(HexColor("#9CAEB8"))
            else:
                c.setDash()
                c.setLineWidth(2.4 if after else 1.65)
                c.setStrokeColor(TEAL if after else COPPER)
            (a, b), (d, e) = nodes[u], nodes[v]
            c.line(a, b, d, e)
            midx, midy = (a + d) / 2, (b + e) / 2
            c.setFillColor(white)
            c.rect(midx - 9, midy - 6, 18, 12, stroke=0, fill=1)
            color = GRAY if not weight else (TEAL if after else COPPER)
            label(c, midx, midy, "1/2" if weight == 0.5 else weight, color, 8.2)
        for a, b in nodes:
            c.setFillColor(INK)
            c.circle(a, b, 4.1, stroke=0, fill=1)
    c.setDash()
    c.setStrokeColor(GRAY)
    c.setLineWidth(1)
    c.line(224, 37.5, 251, 37.5)
    c.line(245, 42, 251, 37.5)
    c.line(245, 33, 251, 37.5)
    c.save()


def build(output):
    source = RESULT / "examples" / "19-6-4.json"
    subprocess.run([sys.executable, "-B", RESULT / "check.py", source], check=True)
    data = json.loads(source.read_text(encoding="utf-8"))
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        witness(folder / "witness.pdf", data)
        circuits(folder / "circuits.pdf")
        contents = (HERE / "note.typ").read_bytes()
        result, warnings = typst.compile_with_warnings(
            contents,
            root=str(folder),
            font_paths=[str(FONT.parent)],
            ignore_system_fonts=True,
            timestamp=1798416000,  # Publication date at midnight UTC for reproducible builds.
        )
        if warnings:
            raise ValueError("\n".join(str(w) for w in warnings))
        output.write_bytes(result)
        print(f"Built {output}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=RESULT / "note.pdf")
    build(parser.parse_args().output)
