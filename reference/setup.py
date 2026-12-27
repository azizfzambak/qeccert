"""Compiles native/ into plain shared libraries, one per processor generation; Python picks one when it starts (src/qecref/native.py).
Needs g++ 12 or clang++ 14, or newer. CXX selects the compiler."""
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path

from setuptools import Distribution, setup
from setuptools.command.bdist_wheel import bdist_wheel
from setuptools.command.build_py import build_py

HERE = Path(__file__).parent
SUFFIX = {"win32": ".dll", "darwin": ".dylib"}.get(sys.platform, ".so")
FLAGS = ["-O3", "-std=c++20", "-frounding-math", "-Wall", "-Wno-psabi", "-shared", "-fvisibility=hidden"]
# GCC on Windows keeps vectors on a stack that is aligned to 16 bytes only (GCC bug 54412), so aligned moves would crash.
FLAGS += ["-static", "-Wa,-muse-unaligned-vector-move"] if sys.platform == "win32" else ["-fPIC"]


def machine():
    """The target: on a Mac, cross-building is announced in ARCHFLAGS."""
    return "arm64" if "arm64" in os.environ.get("ARCHFLAGS", "") else "x86_64" if "x86_64" in os.environ.get("ARCHFLAGS", "") else platform.machine().lower()


def variants():
    if sys.maxsize < 2**32:
        raise SystemExit("qecref needs a 64-bit Python")
    if machine() in ("x86_64", "amd64"):
        return {"v4": ["-march=x86-64-v4"], "v3": ["-march=x86-64-v3"], "base": ["-march=x86-64"]}
    if machine() in ("arm64", "aarch64"):
        return {"base": []}
    raise SystemExit(f"qecref supports x86-64 and arm64, not {platform.machine()}")


class Build(build_py):
    def run(self):
        super().run()
        cxx = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++")
        if not cxx:
            raise SystemExit("qecref needs a C++ compiler (g++ 12 or clang++ 14, or newer) when it is not installed from a wheel")
        target = HERE / "src/qecref" if self.editable_mode else Path(self.build_lib) / "qecref"
        arch = ["-arch", machine()] if sys.platform == "darwin" else []
        jobs = []
        for name, flags in variants().items():
            command = [*cxx.split(), *FLAGS, *arch, *flags, "-o", str(target / f"core_{name}{SUFFIX}"), *sorted(str(f.relative_to(HERE)) for f in (HERE / "native").glob("*.cpp"))]
            print(" ".join(command), flush=True)
            jobs.append(subprocess.Popen(command, cwd=HERE))
        if any([j.wait() for j in jobs]):
            raise SystemExit("the C++ part of qecref did not compile")


class Wheel(bdist_wheel):
    """The libraries do not use Python's C interface: one wheel per system serves every Python 3."""

    def get_tag(self):
        return "py3", "none", super().get_tag()[2]


class Compiled(Distribution):
    def has_ext_modules(self):
        return True


setup(distclass=Compiled, cmdclass={"build_py": Build, "bdist_wheel": Wheel})
