"""Export the SDK's 3D experiments. --watch keeps open viewers in sync."""
from argparse import ArgumentParser
import json
from pathlib import Path
from subprocess import CalledProcessError
import sys
import time

from n import EncounterTrial, Photon, export_encounters

FOLDER = Path(__file__).with_name('experiments')
HTML = Path(__file__).with_suffix('.html')


def read_experiments(folder=FOLDER):
    """Use filenames for stable selection even when the label or sort order changes."""
    result = {}
    for path in sorted(folder.glob('*.json')):
        if path.name.startswith('.') or not path.is_file() or path.is_symlink():
            continue
        try:
            data = json.loads(path.read_text())
            first = Photon(**data.pop('first'))
            second = Photon(**data.pop('second'))
            result[path.name] = EncounterTrial(first=first, second=second, **data)
        except (ValueError, TypeError, KeyError, AttributeError) as exc:
            raise ValueError(f'{path.name} — {exc}') from exc
    return result


def publish(folder=FOLDER, html=HTML, *, watch=False):
    last = None
    while True:
        try:
            revision = [(p.name, p.stat().st_mtime_ns, p.stat().st_size)
                        for p in sorted(folder.glob('*.json')) if not p.is_symlink()]
            if revision != last:
                last = revision
                export_encounters(read_experiments(folder), html=html, duration=6, live=True)
        except (ValueError, TypeError, OSError, CalledProcessError) as exc:
            if not watch:
                raise
            print(exc,file=sys.stderr,flush=True)
        if not watch:
            return
        time.sleep(.5)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--watch', action='store_true')
    publish(watch=parser.parse_args().watch)
