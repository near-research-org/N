"""The Near logo: 𝒩 then Tifinagh ⴻ ⴰ ⵔ (e, a, r); below, the same glyphs isomorphed. Run: python logo.py near.png"""
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.font_manager import FontProperties
tif = "/System/Library/Fonts/Supplemental/NotoSansTifinagh-Regular.otf"
stx = "/System/Library/Fonts/Supplemental/STIXTwoMath.otf"
fig = plt.figure(figsize=(7.2, 3.6), dpi=200)
fig.patch.set_facecolor("#fbfaf7")
ax = fig.add_axes([0, 0, 1, 1]); ax.axis("off"); ax.set_xlim(0, 720); ax.set_ylim(0, 360)
r = fig.canvas.get_renderer()
def row(parts, y, size, colour, g=0.18):
    texts = [ax.text(0, y, s, fontproperties=FontProperties(fname=f, size=sz * size), color=colour, va="baseline")
             for s, f, sz in parts]
    widths = [t.get_window_extent(r).width * 720 / fig.bbox.width for t in texts]
    gap = size * g
    x = (720 - sum(widths) - gap * (len(texts) - 1)) / 2
    for t, w in zip(texts, widths):
        t.set_x(x); x += w + gap
row([("𝒩", stx, 1.12), ("ⴻ", tif, 1), ("ⴰ", tif, 1), ("ⵔ", tif, 1)], 170, 92, "#141414")
row([("ⴻ", tif, 1), ("𝒩", stx, 1.05), ("ⴰ", tif, 1), ("𝒩", stx, 1.05), ("ⵔ", tif, 1)], 85, 24, "#8a857c", 0.55)
fig.savefig(sys.argv[1], facecolor=fig.get_facecolor())
