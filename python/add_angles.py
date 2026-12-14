"""Add two angles with one photon. The answer wraps at 360°."""

from math import atan2, degrees
from pathlib import Path

from n import Photon

a = 45
b = 60

p = Photon.pointer(start_degrees=a, rotation_degrees=b)
page = Path(__file__).with_suffix(".html")
samples = p.sample(until=1, every=0.25, html=page)

print("       x        z    angle")
for sample in samples:
    x, _, z = sample.arrow
    angle = degrees(atan2(z, x)) % 360
    print(f"{sample.angles.x:7.2f}° {sample.angles.z:7.2f}° {angle:7.2f}°")

print(f"Sum = {angle:g}°")
