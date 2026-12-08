"""Reproduce the checks distributed with the paper."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CORE_NODE = (
    "certificates/round89-sixteen.cjs",
    "rounds/berge-fulkerson-round-188-check.mjs",
    "rounds/berge-fulkerson-round-239-check-shore-menus.mjs",
)
CORE_PYTHON = ("certificates/verify_round121.py", "certificates/verify_round122.py")
SUPPORTING_NODE = (
    ("rounds/berge-fulkerson-round-219-check-double-tree.mjs",),
    ("rounds/berge-fulkerson-round-221-check-omitted-paths.mjs",),
    ("rounds/berge-fulkerson-round-221-check-full-paths.mjs",),
    ("rounds/berge-fulkerson-round-221-check-two-point-ear.mjs",),
    ("rounds/berge-fulkerson-round-221-check-two-point-ear.mjs", "--full"),
    ("rounds/berge-fulkerson-round-224-check-four-graph-12.mjs",),
    ("rounds/berge-fulkerson-round-224-check-four-graph-14.mjs",),
    ("rounds/berge-fulkerson-round-226-check-bipartite-quotients.mjs",),
    ("rounds/berge-fulkerson-round-226-check-triangle-free-quotients.mjs",),
    ("rounds/berge-fulkerson-round-226-check-triangle-quotients.mjs",),
    ("rounds/berge-fulkerson-round-226-check-unsplit-quotients.mjs",),
)
LEAN_ROUNDS = (87, 89, 120, 121, 122, 219, 221, 223, 224, 226, 227, 233, 239, 240, 241)


def verify_manifest():
    count = 0
    for line in (ROOT / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = ROOT / name
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        count += 1
    print(f"Verified {count} file checksums.", flush=True)


def run(command):
    print("Running " + " ".join(command), flush=True)
    subprocess.run(command, check=True, cwd=ROOT, env={**os.environ, "PYTHONOPTIMIZE": ""})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest-only", action="store_true")
    parser.add_argument("--certificates", action="store_true")
    parser.add_argument("--supporting", action="store_true")
    parser.add_argument("--node", default="node")
    parser.add_argument("--lean", metavar="EXECUTABLE")
    args = parser.parse_args()

    if args.manifest_only:
        verify_manifest()
        return
    if not (args.certificates or args.supporting or args.lean):
        parser.error("Choose --certificates, --supporting, --lean, or --manifest-only.")
    if args.certificates:
        for path in CORE_PYTHON:
            run([sys.executable, "-B", path])
        for path in CORE_NODE:
            run([args.node, path])
    if args.supporting:
        for invocation in SUPPORTING_NODE:
            run([args.node, *invocation])
    if args.lean:
        version = subprocess.check_output([args.lean, "--version"], text=True)
        if "version 4.19.0," not in version:
            raise SystemExit(f"Lean 4.19.0 required, got {version.strip()}")
        print(version.strip(), flush=True)
        for number in LEAN_ROUNDS:
            run([args.lean, "-DwarningAsError=true", f"lean/BergeFulkersonRound{number}.lean"])


if __name__ == "__main__":
    main()
