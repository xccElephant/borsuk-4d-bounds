"""Offline replay of the certificates for Five-part Borsuk partitions in four dimensions."""

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CHECK = ROOT / "verification"
VENDOR = CHECK / "pullagurla"
TREE = ROOT / "certificates/small.tree"
BOXES = ROOT / "certificates/large.json"


def inputs():
    expected = {
        TREE: "148010071fa3218f843d618617a2c024aba1a72fdbec5f9442250b23dc01bee7",
        BOXES: "f2cc2471c14b4bd63fddcdb8cb43b7b8c12dffa495fc9017da2757f3cbe51f0e",
    }
    for path, digest in expected.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected certificate content: {path.name}")
    with TREE.open("rb") as inp:
        header = inp.readline().split()
    if (
        header
        != (
            b"HEADER 30922 100000 13962 11200 2762 17500 150000 "
            b"100000 10000000 100000000 10000000000 178617"
        ).split()
    ):
        raise ValueError(
            "The tree does not encode the stated radius, phases and scales."
        )
    print("Certificate digests and tree parameters checked.", flush=True)


def execute(command, expected):
    result = subprocess.run(
        command, cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE
    )
    print(result.stdout, end="", flush=True)
    for marker in expected:
        if marker not in result.stdout:
            raise RuntimeError(f"Missing required verifier output: {marker}")


def large():
    for script, markers in [
        ("large.py", ["Boxes 149 subcells 330", "LARGE PASS:", "999983828"]),
        ("lens.py", ["731/2000", "236196"]),
        ("asymmetric.py", ["ASYMMETRIC PASS:", "4995821/5000000"]),
    ]:
        execute([sys.executable, "-E", "-s", "-B", CHECK / script], markers)


def small_python():
    execute(
        [sys.executable, "-I", "-B", VENDOR / "verify_independent_exact.py", TREE],
        [
            "CLEAN-ROOM EXACT PYTHON PASS",
            "30922/100000",
            "nodes=178617",
            "3d_leaves=29925981",
        ],
    )


def small_c():
    with tempfile.TemporaryDirectory(prefix="borsuk-") as temp:
        for src, markers in [
            (
                "verify_3phase_exact.c",
                [
                    "ALL CHECKS PASSED: certificate accepted for r = 30922/100000",
                    "178617 nodes",
                    "29925981 leaves",
                ],
            ),
            (
                "cleanroom_verify_cert_c99.c",
                [
                    "CLEANROOM C99 PASS: r=30922/100000 nodes=178617",
                    "3d=29925981",
                ],
            ),
        ]:
            exe = Path(temp) / src[:-2]
            subprocess.run(
                [
                    os.environ.get("CC", "cc"),
                    "-std=c99",
                    "-O3",
                    "-ftrapv",
                    VENDOR / src,
                    "-o",
                    exe,
                ],
                cwd=ROOT,
                check=True,
            )
            execute([exe, TREE], markers)


def main():
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10 or later without -O or -OO.")
    runs = {"large": large, "small-c": small_c, "small-python": small_python}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", nargs="?", choices=["all", *runs], default="all")
    selected = parser.parse_args().check
    inputs()
    for label, check in runs.items():
        if selected in ("all", label):
            print(f"Checking {label} ...", flush=True)
            check()
    print(f"PASS: {selected}", flush=True)


if __name__ == "__main__":
    main()
