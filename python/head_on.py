"""Export a single head-on encounter with the SDK's continuous overlap rule."""
from pathlib import Path

from n import Photon, head_on


if __name__ == '__main__':
    left = Photon(position=(0,-3,0), x=1, y=0, z=1, hand=-1)
    right = Photon(position=(0,3,0), x=1, y=0, z=1, hand=1, t=-1)
    head_on(left, right, html=Path(__file__).with_suffix('.html'))
