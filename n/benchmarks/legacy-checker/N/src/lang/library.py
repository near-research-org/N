"""Versioned bundled modules and explicit third-party module directories."""
import hashlib
import json
import os
from pathlib import Path
import re
import zipfile


def module_name(name):
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.-]*', name) or '..' in name:
        raise ValueError(f"invalid module name: {name!r}")
    return name


def snapshot(modules, source_versions=None):
    hashes = {name: hashlib.sha256(data).hexdigest() for name, data in sorted(modules.items())}
    payload = {'modules': hashes, 'sources': source_versions} if source_versions else hashes
    encoded = json.dumps(payload, sort_keys=True, separators=(',', ':')).encode()
    return {'format': 'n1.stdlib.v1', 'version': 'sha256:' + hashlib.sha256(encoded).hexdigest(),
            'modules': hashes, **({'sources': source_versions} if source_versions else {})}


def source_manifest(raw, modules):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f'duplicate source manifest key: {key}')
            result[key] = value
        return result
    record = json.loads(raw, object_pairs_hook=unique)
    if (not isinstance(record, dict) or record.get('format') != 'n1.source.v1'
            or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]*', str(record.get('name', '')))
            or record.get('status') not in ('source-only', 'formal-import-pending')
            or not isinstance(record.get('modules'), dict) or not record['modules']
            or not isinstance(record.get('dictionary'), dict)
            or not isinstance(record.get('provenance'), list) or not record['provenance']):
        raise ValueError('invalid source package manifest')
    payload = {key: value for key, value in record.items() if key not in ('version', 'source_sha256')}
    encoded = json.dumps(payload, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()
    digest = hashlib.sha256(encoded).hexdigest()
    if record.get('source_sha256') != digest or record.get('version') != 'sha256:' + digest:
        raise ValueError('source manifest version digest mismatch')
    from serial import numeral
    from syntax import FUNCTIONS, parse_module
    previous = FUNCTIONS.copy()
    actual = set()
    try:
        for filename, expected in record['modules'].items():
            if not filename.endswith('.n'):
                raise ValueError('invalid source module filename')
            name = module_name(filename[:-2])
            data = modules.get(name)
            if data is None or hashlib.sha256(data).hexdigest() != expected:
                raise ValueError(f'source module digest mismatch: {name}')
            FUNCTIONS.clear()
            parsed = parse_module(data.decode('utf-8'), numeral)
            if parsed['name'] != name or set(parsed['uses']) - {'logic'}:
                raise ValueError('source module name or dependencies differ from the source-only contract')
            for item in parsed['items']:
                if item['kind'] != 'target':
                    raise ValueError('source-only declarations must be targets')
                key = (name, item['name'])
                if key in actual:
                    raise ValueError('duplicate source target')
                actual.add(key)
        declarations = record.get('declarations', [])
        if (not isinstance(declarations, list) or not declarations
                or any(not isinstance(item, dict) or not isinstance(item.get('module'), str)
                       or not isinstance(item.get('name'), str)
                       or item.get('status') not in ('definition', 'source-theorem', 'conjecture')
                       for item in declarations)):
            raise ValueError('invalid source declaration status')
        if len(actual) != len(declarations) or actual != {(item['module'], item['name']) for item in declarations}:
            raise ValueError('source declarations differ from their targets')
    finally:
        FUNCTIONS.clear()
        FUNCTIONS.update(previous)
    return record


class Library:
    def __init__(self, directory, roots=None):
        self.directory = Path(directory)
        archive = getattr(globals().get('__loader__'), 'archive', None)
        self.archive = archive if archive and str(self.directory) == str(Path(archive) / 'lib') else None
        self.standard = {}
        self.citations = {}
        self.bundled_sources = {}
        if self.archive:
            with zipfile.ZipFile(self.archive) as bundle:
                names = bundle.namelist()
                if len(names) != len(set(names)):
                    raise ValueError('duplicate file in N1 bundle')
                for path in names:
                    if path.startswith('lib/') and path.endswith('.n'):
                        name = module_name(path[4:-2])
                        self.standard[name] = bundle.read(path)
                for path in names:
                    if path.startswith('sources/') and path.endswith('/source.json'):
                        record = source_manifest(bundle.read(path), self.standard)
                        if path != f"sources/{record['name']}/source.json" or record['name'] in self.citations:
                            raise ValueError('duplicate or misplaced source manifest')
                        self.citations[record['name']] = record
                        self.bundled_sources[record['name']] = record['version']
                recorded = json.loads(bundle.read('stdlib.json'))
                if recorded != snapshot(self.standard, self.bundled_sources):
                    raise ValueError('bundled standard library differs from its snapshot')
        else:
            self.standard = self._directory(self.directory)
        self.sources = {name: str(self.directory / (name + '.n')) for name in self.standard}
        self.external = {}
        if roots is None:
            roots = [p for p in os.environ.get('N1_PATH', '').split(os.pathsep) if p]
        for root in roots:
            root = Path(root)
            modules = self._directory(root)
            for name, data in modules.items():
                if name in self.sources:
                    raise ValueError(f"ambiguous module {name!r}: {self.sources[name]} and {root / (name + '.n')}")
                self.sources[name] = str(root / (name + '.n'))
                self.external[name] = data
            manifest = root / 'source.json'
            if manifest.exists():
                if manifest.is_symlink() or not manifest.is_file():
                    raise ValueError('source manifest must be a regular file')
                record = source_manifest(manifest.read_bytes(), modules)
                if {name + '.n' for name in modules} != set(record['modules']):
                    raise ValueError('source package has unlisted modules')
                if record['name'] in self.citations:
                    raise ValueError('duplicate source package name')
                self.citations[record['name']] = record

    @staticmethod
    def _directory(root):
        if not root.is_dir():
            raise ValueError(f"module directory does not exist: {root}")
        modules = {}
        for path in sorted(root.glob('*.n')):
            if path.is_symlink() or not path.is_file():
                raise ValueError(f"module is not a regular file: {path}")
            modules[module_name(path.stem)] = path.read_bytes()
        return modules

    def names(self):
        return sorted(self.sources)

    def read(self, name):
        module_name(name)
        data = self.standard.get(name, self.external.get(name))
        if data is None:
            raise ValueError(f"module not found: {name}")
        return self.sources[name], data.decode('utf-8')

    def describe(self):
        return {**snapshot(self.standard, self.bundled_sources), 'bundled': bool(self.archive),
                'third_party': {name: hashlib.sha256(data).hexdigest()
                                for name, data in sorted(self.external.items())}}

    def source_records(self, name=None):
        records = [record for key, record in sorted(self.citations.items())
                   if name is None or name == key or name + '.n' in record['modules']
                   or any(item['name'] == name for item in record['declarations'])]
        if name is not None and not records:
            raise ValueError(f'no source metadata for: {name}')
        return [{**record, 'kernel_verified': False, 'meaning_verified': False,
                 'verification': 'source-only: statements, no imported proof or new axiom'} for record in records]
