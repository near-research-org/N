"""Run the existing N channel and the independent QED reference side by side."""
from pathlib import Path
from dataclasses import replace
from n import Photon, overlap, right_angle, export_event
import qed


a = Photon.from_degrees(position=(0, -5, 0), t=0,   x=135, y=90, z=135, E=1)
b = Photon.from_degrees(position=(0,  5, 0), t=180, x=45,  y=90, z=135, E=1)

if __name__ == '__main__':
    page = Path(__file__).with_suffix('.html')
    print(overlap(a, b))
    channel = right_angle(a, b, html=page)
    # Keep the separate high-energy reference in its original regime.
    reference = qed.scatter(replace(a, energy=1e-18), replace(b, energy=1e-18), seed=0)
    export_event(reference, page.with_name('reference.html'))
    for event in (channel, reference):
        print(f"{event.model}   folded angle {event.angle:.2f}°")
        for site, ray in event.at(2*event.meeting):
            print(f"site {site}   E {ray.energy:.5g}   hand {ray.hand:+d}",
                  "  flight", *(f"{v:.2f}°" for v in ray.angles))
