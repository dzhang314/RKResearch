#!/usr/bin/env python3
"""Resolve exactly the pinned external fixed-polynomial driver."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
here=Path(__file__).resolve().parent
roots=environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep)
name, digest=(here/'PINNED.tsv').read_text().splitlines()[-1].split('\t')
for root in roots:
    folder=Path(root).resolve()/name
    pin=folder/'SHA256SUMS'
    if pin.is_file() and sha256(pin.read_bytes()).hexdigest()==digest:
        print(folder/'checks.py')
        break
else:
    raise AssertionError((name,digest))
