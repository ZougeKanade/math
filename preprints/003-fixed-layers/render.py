"""Render a compiled displays.pdf as cropped, self-contained SVG equations.

Run from the preprint directory with Python 3, PyMuPDF and Pillow.
The light paper background keeps the paths readable in either GitHub theme.
"""
from pathlib import Path
import re
import xml.etree.ElementTree as ET

import pymupdf as pdf
from PIL import Image, ImageOps


def render(page):
    # Include every painted mark, including rules, limits and equation tags.
    scale = 3
    pix = page.get_pixmap(matrix=pdf.Matrix(scale, scale), colorspace=pdf.csGRAY)
    ink = ImageOps.invert(Image.frombytes("L", (pix.width, pix.height), pix.samples))
    bounds = ink.getbbox()
    if not bounds or min(bounds[:2]) < 3 or bounds[2] >= pix.width - 3 or bounds[3] >= pix.height - 3:
        raise ValueError(f"Empty or clipped display on page {page.number + 1}")
    box = pdf.Rect(*(x / scale for x in bounds)) + (-7, -6, 7, 6)
    page.set_cropbox(box)
    svg = page.get_svg_image(matrix=pdf.Matrix(1.55, 1.55), text_as_path=True)
    svg = re.sub(r'(\s(?:width|height)="[\d.]+)pt"', r'\1"', svg, count=2)
    svg = re.sub(r'(<svg\b[^>]*>)', r'\1' + '\n<rect width="100%" height="100%" fill="white"/>', svg, count=1)
    tree = ET.fromstring(svg)
    assert '<script' not in svg and '<image' not in svg
    for node in tree.iter():
        for key, value in node.attrib.items():
            if key.endswith("href"):
                assert value.startswith("#")
    return svg


if __name__ == "__main__":
    folder = Path("equations")
    folder.mkdir(exist_ok=True)
    with pdf.open("displays.pdf") as document:
        for index, page in enumerate(document, 1):
            (folder / f"{index:03}.svg").write_text(render(page), encoding="utf-8", newline="\n")
