"""Loads the compiled part. QECREF_CORE = v4, v3 or base forces one of the variants."""
import ctypes
import os
import sys
from pathlib import Path

import numpy as np

SUFFIX = {"win32": ".dll", "darwin": ".dylib"}.get(sys.platform, ".so")
FOLDER = Path(__file__).parent


def _supported():
    """Variants for this processor, fastest first. The base library itself reads the processor's features."""
    base = FOLDER / f"core_base{SUFFIX}"
    if not base.exists():
        raise ImportError(f"{base} is missing: qecref was not built. Install it with pip.")
    level = ctypes.CDLL(str(base)).qecref_processor()
    return [name for name, least in (("v4", 4), ("v3", 3), ("base", 0)) if level >= least and (FOLDER / f"core_{name}{SUFFIX}").exists()]


VARIANT = os.environ.get("QECREF_CORE") or _supported()[0]
LIB = ctypes.CDLL(str(FOLDER / f"core_{VARIANT}{SUFFIX}"))
_p, _i, _c = ctypes.c_void_p, ctypes.c_int, ctypes.c_char_p
for _name, _result, _arguments in (
    ("qecref_model", _p, [_i, _i, _p, _p, _p, _p, _c, _i]),
    ("qecref_fast_model", _p, [_i, _i, _p, _p, _p, _p, _c, _i]),
    ("qecref_free_model", None, [_p]),
    ("qecref_free_fast_model", None, [_p]),
    ("qecref_certify", _i, [_p, _p, _p, _i, _p, _c, _i]),
    ("qecref_decode", _i, [_p, _p, _i, _p, _p, _c, _i]),
):
    getattr(LIB, _name).restype, getattr(LIB, _name).argtypes = _result, _arguments


class Handle:
    """A compiled model. It is never changed after it is made, so threads may share it."""

    def __init__(self, model, fast):
        self._free = LIB.qecref_free_fast_model if fast else LIB.qecref_free_model
        make = LIB.qecref_fast_model if fast else LIB.qecref_model
        text = ctypes.create_string_buffer(300)
        self.pointer = make(model.num_detectors, len(model.probability), model.logical.ctypes.data, model.probability.ctypes.data,
                            model.begin.ctypes.data, model.detectors.ctypes.data, text, len(text))
        if not self.pointer:
            raise ValueError(text.value.decode())

    def __del__(self):
        if getattr(self, "pointer", None):
            self._free(self.pointer)
            self.pointer = None


def certify(handle, fired, stages):
    """One shot. Returns kept mass 0, 1, charge 0, 1, certified, stages used, seconds, and whether mass 0, 1 may serve as lower bounds."""
    out, text = np.empty(9), ctypes.create_string_buffer(300)
    if LIB.qecref_certify(handle.pointer, fired.ctypes.data, stages.ctypes.data, len(stages), out.ctypes.data, text, len(text)):
        raise RuntimeError(text.value.decode())
    return out


def decode(handle, fired, settings):
    """Rows of shots. Returns estimated mass 0, 1 and a status per shot."""
    out, text = np.empty((len(fired), 3)), ctypes.create_string_buffer(300)
    if LIB.qecref_decode(handle.pointer, fired.ctypes.data, len(fired), settings.ctypes.data, out.ctypes.data, text, len(text)):
        raise RuntimeError(text.value.decode())
    return out
