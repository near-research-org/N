"""Use --probe to measure contact without choosing a scattering channel.

The original no-argument demo exports the selected channel and QED reference.
"""
from argparse import ArgumentParser
from pathlib import Path
from dataclasses import replace
from n import Photon, contact, overlap, right_angle, export_event
import qed


a = Photon.from_degrees(position=(0, -5, 0), t=0,   x=135, y=90, z=135, E=1)
b = Photon.from_degrees(position=(0,  5, 0), t=180, x=45,  y=90, z=135, E=1)

def probe(left, right):
    hit = contact(left, right)
    print(f"Meet at {hit.site} after {hit.meeting:g} Planck times")
    print("Combined structural fields", *hit.fields)
    modes = [p.wave_at(hit.meeting, hit.site) for p in (left, right)]
    print("Combined optical fields", *modes[0].fields.combined(modes[1].fields))
    print("Directions from reusing the four endpoints")
    for p, q in hit.pairings():
        print(" ", p.direction, q.direction)
    print("Optical matches and differences from incoming derivatives")
    print("  axis                     hands       time         space")
    for case in hit.compare(*modes):
        l, r = case.modes
        print(f"  {str(l.direction):24s} {l.hand:+d} {r.hand:+d}    "
              f"{case.time_error:10.5g}    {case.space_error:10.5g}")


def export_examples():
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


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--probe', action='store_true', help='inspect the incoming photons only')
    if parser.parse_args().probe:
        probe(a, b)
    else:
        export_examples()
