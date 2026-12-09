#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
"""Check the local proof and run the pinned EthLib replay; no wallet or network."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

if len(sys.argv) != 3:
    sys.exit("Usage: python3 run.py /absolute/path/to/pinned/EthLib /absolute/path/to/lean")
root, lean = map(lambda p: Path(p).resolve(), sys.argv[1:])
here = Path(__file__).resolve().parent
assert "version 4.36.0" in subprocess.check_output([lean, "--version"], text=True)
manifest = here / "ETHLIB-SOURCE-SHA256.txt"
for line in manifest.read_text().splitlines():
    digest, rel = line.split("  ", 1)
    if hashlib.sha256((root / rel).read_bytes()).hexdigest() != digest:
        sys.exit(f"Not the expected pinned source: {rel}")

cache = here / ".replay-cache"
cache.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(cache))
seen = set()
def build(module):
    if module in seen:
        return
    seen.add(module)
    rel = Path(module.replace(".", "/") + ".lean")
    src = root / rel
    if not src.is_file():
        if module.startswith(("Std.", "Lean.", "Init.")):
            return
        raise RuntimeError("Missing module: " + module)
    for dep in re.findall(r"^(?:(?:public|private|meta) )*import ([\w.]+)", src.read_text(), re.M):
        build(dep)
    dst = cache / rel.with_suffix(".olean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    if not dst.exists():
        subprocess.run([lean, "--trust=0", "-j1", "-o", dst, rel], cwd=root, env=env, check=True)

build("EthLib.Consensus.Transition.Preregistrations")
subprocess.run([lean, "--trust=0", "-DwarningAsError=true", "-j1", "-o",
                cache / "PreregistrationExpiry.olean", "PreregistrationExpiry.lean"],
               cwd=here, env=env, check=True)
subprocess.run([lean, "--trust=0", "-DwarningAsError=true", "-j1", "ReplayDemo.lean"],
               cwd=here, env=env, check=True)
