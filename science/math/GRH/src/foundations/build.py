#!/usr/bin/env python3
"""Rebuild retained RH foundations against the pinned, prebuilt Lean dependencies.

Run with --list to inspect the source dependency order without compiling anything.
This does not build Mathlib or the external OpenAI slice.
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from build_support import compiler_environment, FOUNDATION_BUILD


def source_order(modules=()):
    sources = {path.stem: path for path in HERE.glob('*.lean')}
    order, visiting, visited = [], set(), set()
    unknown = set(modules) - sources.keys()
    if unknown:
        raise ValueError('Unknown foundation modules: ' + ', '.join(sorted(unknown)))

    def visit(module):
        if module in visiting:
            raise ValueError(f'Circular foundation import: {module}')
        if module in visited:
            return
        visiting.add(module)
        for line in sources[module].read_text().splitlines():
            match = re.match(r'\s*(?:public\s+)?(?:meta\s+)?import\s+(.+)', line)
            if match:
                for dependency in match.group(1).split('--', 1)[0].split():
                    if dependency in sources:
                        visit(dependency)
        visiting.remove(module)
        visited.add(module)
        order.append(sources[module])

    for module in modules or sorted(sources):
        visit(module)
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true')
    parser.add_argument('modules', nargs='*', help='Module names; default: all retained foundations.')
    args = parser.parse_args()
    try:
        sources = source_order(args.modules)
    except ValueError as error:
        parser.error(str(error))
    if args.list:
        print('\n'.join(source.stem for source in sources))
        return
    cfg = compiler_environment()
    if not Path(cfg['lean']).is_file():
        raise SystemExit(f"Restore the pinned Lean toolchain first: {cfg['lean']}")
    FOUNDATION_BUILD.mkdir(exist_ok=True)
    env = {**os.environ, 'LEAN_PATH': cfg['LEAN_PATH']}
    for source in sources:
        print(source.name, flush=True)
        subprocess.run([
            cfg['lean'], '-o', str(FOUNDATION_BUILD / (source.stem + '.olean')),
            '-i', str(FOUNDATION_BUILD / (source.stem + '.ilean')), source.name,
        ], cwd=HERE, env=env, check=True)


if __name__ == '__main__':
    main()
