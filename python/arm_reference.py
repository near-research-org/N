"""Apple ARM64 arithmetic reference and single-word output pulse."""

import ctypes
from functools import lru_cache
from pathlib import Path
import platform
import shutil
import subprocess
from tempfile import TemporaryDirectory


def supported():
    return (platform.system() == 'Darwin' and platform.machine() == 'arm64'
            and shutil.which('clang') is not None)


@lru_cache(maxsize=1)
def _native():
    if not supported():
        raise NotImplementedError('Requires Apple ARM64 and clang')
    with TemporaryDirectory() as folder:
        source = Path(__file__).with_suffix('.S')
        library = Path(folder) / 'reference.dylib'
        subprocess.run(['clang', '-dynamiclib', source, '-o', library], check=True)
        lib = ctypes.CDLL(str(library))
        pointer = ctypes.POINTER(ctypes.c_uint64)
        lib.spin_reference.argtypes = [pointer, ctypes.c_uint64]
        lib.spin_reference.restype = ctypes.c_uint64
        lib.increment_word.argtypes = [pointer]
        lib.increment_word.restype = ctypes.c_uint64
        return lib


def arm_reference(bits):
    """Read independent 64-bit words. Return the three-input sum or a strict majority."""
    if len(bits) not in (3, 30) or any(bit not in (0, 1) for bit in bits):
        raise ValueError('Expected three or thirty input bits')
    data = (ctypes.c_uint64 * len(bits))(*bits)
    return _native().spin_reference(data, len(bits))


def _increment_python(word):
    word.value = (word.value + 1) % (1 << 64)
    return word.value


def increment_word(words, index):
    """Increment one uint64 in place, returning its wrapped value. Single writer."""
    view = memoryview(words)
    if (view.readonly or not view.c_contiguous or view.ndim != 1
            or view.format != 'Q' or view.itemsize != 8):
        raise TypeError("Expected a writable contiguous array of 'Q' words")
    if type(index) is not int:
        raise TypeError('Expected an integer word index')
    if not 0 <= index < len(view):
        raise IndexError('Word index outside buffer')
    word = ctypes.c_uint64.from_buffer(view, index * 8)
    if ctypes.addressof(word) % 8:
        raise ValueError('Expected an 8-byte aligned word')
    if not supported():
        return _increment_python(word)
    return _native().increment_word(ctypes.byref(word))
