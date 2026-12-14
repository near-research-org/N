from pathlib import Path
from n import Photon

p = Photon.from_degrees(t=0, x=135, y=90, z=135, E=1)
page = Path(__file__).with_name("photon.html")
samples = p.sample(until=8, every=0.25, html=page)

print("       t        x        y        z    E")
for s in samples:
    print(*(f"{v:7.2f}°" for v in s.angles), f"{s.E:4g}")

print(page.as_uri())
