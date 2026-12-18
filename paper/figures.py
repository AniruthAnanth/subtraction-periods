"""Generate the vector illustrations for the note with ReportLab."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
INK = "#182E42"
SUB = "#485F72"
TEAL = "#006B61"
RUST = "#AA4223"
FAINT = "#E9EFF3"
MINT = "#D8EEE9"
PEACH = "#F9E2D6"
WHITE = "#FFFFFF"


def sheet(file, height):
    pdf = Canvas(str(HERE / file), pagesize=(460, height),
                 pageCompression=1, invariant=1)
    pdf.setAuthor("Aniruth Ananthanarayanan")
    pdf.setTitle("Exponential periods in subtraction games")
    pdf.setCreator("ReportLab")
    return pdf


def line(c, x, y, u, v, color=SUB, width=.7):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x, y, u, v)


def label(c, x, y, text, size=9, face="Helvetica", color=INK, center=False):
    c.setFillColor(HexColor(color))
    c.setFont(face, size)
    (c.drawCentredString if center else c.drawString)(x, y, text)


def box(c, x, y, w, h, color):
    c.setFillColor(HexColor(color))
    c.rect(x, y, w, h, stroke=0, fill=1)


def counter():
    c = sheet("counter.pdf", 114)
    label(c, 0, 99, "Pass", 9, "Helvetica-Bold", SUB)
    for i in range(11):
        x = 81 + i*34.5
        label(c, x+15.4, 99, str(i), 9, "Helvetica", SUB, True)
    for row, (name, col, bg) in enumerate(
            [("Running", TEAL, MINT), ("With 98", RUST, PEACH)]):
        y = 64 - 31*row
        label(c, 0, y+7, name, 10, "Helvetica-Bold", col)
        for i in range(11):
            x = 81 + i*34.5
            val = (i+1) % 8 if row == 0 or i < 8 else 1
            box(c, x, y, 31, 21, FAINT if i < 8 else bg)
            label(c, x+15.5, y+7, format(val, "03b"), 10, "Courier-Bold",
                  col if i >= 8 else INK, True)
            if i < 8 and val == 0:
                line(c, x, y, x+31, y, INK, 1.2)
    line(c, 355.3, 30, 355.3, 91, RUST, 1.1)
    line(c, 355.3, 30, 355.3, 17, RUST, 1.1)
    line(c, 355.3, 17, 302, 17, RUST, 1.1)
    label(c, 80, 13.5, "First overflow. The next pulse is suppressed with 98.",
          9.1, "Helvetica", RUST)
    c.showPage()
    c.save()


def trace():
    # One running tile, with bit y=1 and incoming carry u=1, away from j=0.
    active = {0, 1, 4, 32, 146, 177, 232}
    slots = [0, 1, 4, 24, 32, 74, 120, 146, 154, 164, 177, 226, 232, 242]
    c = sheet("tile.pdf", 100)
    for j, pos in enumerate(slots):
        x = 3 + j*32.6
        on = pos in active
        box(c, x, 33, 28.8, 23, TEAL if on else FAINT)
        label(c, x+14.4, 41, "1" if on else "0", 11,
              "Helvetica-Bold", WHITE if on else SUB, True)
        label(c, x+14.4, 61, str(pos), 9, "Helvetica", INK, True)
    for a, b, title in ((0, 2, "Markers"), (3, 5, "Control"),
                        (6, 10, "Data and clock"), (11, 13, "Logic")):
        x, u = 3+a*32.6, 31.8+b*32.6
        line(c, x, 76, u, 76, TEAL, .85)
        label(c, (x+u)/2, 82, title, 9.4, "Helvetica-Bold", TEAL, True)
    label(c, 3, 11, "Losing offsets", 9, "Helvetica-Bold", TEAL)
    label(c, 72, 11, "0, 1, 4, 32, 146, 177, 232", 9, "Helvetica", INK)
    label(c, 248, 11, "Carry out", 9, "Helvetica-Bold", TEAL)
    label(c, 294, 11, "1", 9.2, "Helvetica", INK)
    label(c, 337, 11, "Output bit", 9, "Helvetica-Bold", TEAL)
    label(c, 388, 11, "0", 9.2, "Helvetica", INK)
    c.showPage()
    c.save()


if __name__ == "__main__":
    counter()
    trace()
