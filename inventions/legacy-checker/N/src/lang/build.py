"""Build the native N1 Python application and its current library as one compressed file."""
import argparse
import json
from pathlib import Path
import zipfile

from library import Library, snapshot, source_manifest


def build(output, source=Path(__file__).resolve().parent, source_packages=()):
    source, output = Path(source), Path(output)
    modules = Library(source / 'lib', roots=[]).standard
    files = {name: (source / name).read_bytes()
             for name in ('n.py', 'kernel.py', 'syntax.py', 'serial.py', 'library.py')}
    files.update({'tactics/' + path.name: path.read_bytes()
                  for path in sorted((source / 'tactics').glob('*.py'))})
    source_versions = {}
    for directory in source_packages:
        directory = Path(directory)
        targets = Library(directory, roots=[]).standard
        manifest = directory / 'source.json'
        if manifest.is_symlink() or not manifest.is_file():
            raise ValueError('source manifest must be a regular file')
        raw = manifest.read_bytes()
        record = source_manifest(raw, targets)
        if record['name'] in source_versions or modules.keys() & targets.keys():
            raise ValueError('source package or module duplicates a bundled name')
        if {name + '.n' for name in targets} != set(record['modules']):
            raise ValueError('source package has unlisted modules')
        modules.update(targets)
        files[f"sources/{record['name']}/source.json"] = raw
        source_versions[record['name']] = record['version']
    files.update({'lib/' + name + '.n': data for name, data in modules.items()})
    files['stdlib.json'] = (json.dumps(snapshot(modules, source_versions), indent=2, sort_keys=True) + '\n').encode()
    files['__main__.py'] = b'import sys\nfrom n import main\nsys.exit(main(sys.argv[1:]))\n'
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open('wb') as stream:
        stream.write(b'#!/usr/bin/env python3\n')
        with zipfile.ZipFile(stream, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
            for name, data in sorted(files.items()):
                info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
                info.external_attr = 0o100644 << 16
                bundle.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    output.chmod(0o755)
    return {'application': str(output), 'bytes': output.stat().st_size,
            'stdlib': snapshot(modules, source_versions)['version'], 'sources': source_versions,
            'requires': 'Python 3.12+'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--source-package', type=Path, action='append', default=[])
    args = parser.parse_args()
    print(json.dumps(build(args.output, source_packages=args.source_package), indent=2))
