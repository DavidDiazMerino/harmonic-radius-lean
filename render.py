"""Render NOTE.md with ReportLab and the DejaVu font family."""
from pathlib import Path
import re
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

for face in ('DejaVuSerif', 'DejaVuSans', 'DejaVuSans-Bold'):
    pdfmetrics.registerFont(TTFont(face, face + '.ttf'))
base = Path(__file__).parent
out = base / 'output/pdf/harmonic-radius.pdf'
out.parent.mkdir(parents=True, exist_ok=True)
doc = Canvas(str(out), pagesize=A4, invariant=True)
doc.setTitle('A sharp harmonic index bound for graphs of maximum degree three')
doc.setAuthor('Merino’s Lab')
w, h = A4
ink, accent, muted = '#182B38', '#006961', '#496579'
body, bold, sans = 'DejaVuSerif', 'DejaVuSans-Bold', 'DejaVuSans'
left = 51
width = w - 2*left


def line(x, y, value, face=sans, size=9, color=muted):
    doc.setFillColor(HexColor(color))
    doc.setFont(face, size)
    doc.drawString(x, y, value)


def page(number):
    line(left, h-39, 'MERINO’S LAB     /     GRAPH THEORY', bold, 9, accent)
    line(w-145, h-39, '17 DECEMBER 2026', sans, 9)
    doc.setStrokeColor(HexColor('#ACCAC7'))
    doc.line(left, h-49, w-left, h-49)
    doc.line(left, 45, w-left, 45)
    line(left, 29, 'Research note     /     Harmonic index and radius     /     AI-assisted preprint')
    line(w-80, 29, f'{number} / 3', bold, 9, accent)
    return h-63


def witness(y):
    # The four labels above and below the edges are contributions to H.
    pts = [(184, y-27), (259, y-27), (334, y-27), (409, y-27), (259, y-83)]
    doc.setLineWidth(1.6)
    doc.setStrokeColor(HexColor(accent))
    for a, b in [(0, 1), (1, 2), (2, 3), (1, 4)]:
        doc.line(*pts[a], *pts[b])
    for i, (x, v) in enumerate(pts):
        doc.setFillColor(HexColor(accent if i == 1 else ink))
        doc.circle(x, v, 10, fill=1, stroke=0)
        line(x-3, v-3, str(i), bold, 9, '#FFFFFF')
    for x, label in [(212, '1/2'), (287, '2/5'), (362, '2/3')]:
        line(x, y-20, label)
    line(269, y-59, '1/2')
    doc.setLineWidth(1)
    return y-105


y = page(1)
for block in (base / 'NOTE.md').read_text(encoding='utf8').strip().split('\n\n'):
    if block.startswith(('## 3.', '## 5.')):
        print('Bottom margin', round(y))
        doc.showPage()
        y = page(int(block[3])//2 + 1)
    title, heading, eq = block.startswith('# '), block.startswith('## '), block.startswith('> ')
    ref = block.startswith('[')
    face, size, leading, color, pad = body, 10.6, 15.0, ink, 0
    if title:
        face, size, leading = bold, 22, 27
    if heading:
        face, size, leading, color = bold, 14, 18, accent
        y -= 6
    if eq:
        face, size, leading, color, pad = sans, 11.5, 17, accent, 10
    if ref:
        face, size, leading, color = sans, 9.2, 12.6, muted
    block = re.sub(r'^(##? |> )', '', block).replace('\n- ', '<br/>• ')
    if block.startswith('- '):
        block = '• ' + block[2:]
    block = re.sub(r'\*\*(.*?)\*\*', r'<font name="DejaVuSans-Bold">\1</font>', block)
    block = re.sub(r'\[([^]]+)\]\((https://[^)]+)\)', r'<a color="#006961" href="\2">\1</a>', block)
    para = Paragraph(block, ParagraphStyle('p', fontName=face, fontSize=size,
                     leading=leading, textColor=HexColor(color), alignment=int(eq)))
    _, height = para.wrap(width-2*pad, h)
    y -= height+pad
    if eq:
        doc.setFillColor(HexColor('#EBF6F4'))
        doc.rect(left, y-pad, width, height+2*pad, fill=1, stroke=0)
    para.drawOn(doc, left+pad, y)
    y -= pad+(5 if ref else 7)
    if block.startswith('<font') and 'five-vertex' in block:
        y = witness(y)
print('Bottom margin', round(y))
doc.save()
