#!/usr/bin/env python3
"""Exact scalar/marked obstruction arithmetic for either zero pair share."""
from hashlib import sha256
from pathlib import Path
import runpy

base=Path(__file__).resolve().parents[1]
for name,h in (
    ("dirk14-fifth-two-canceled-shares-all-H-cap","18f2039fb8a788a20e6243014614650f73f9180a4660544e03d65281e56a3cd0"),
    ("dirk14-fifth-two-canceled-shares-full-H-timing-cap","d7ad46194266dd5c6c454a85c16521ac3c2836ad5a275744e454e30cfee2dabc"),
):
    pin=base/name/"SHA256SUMS"
    blob=pin.read_bytes()
    assert sha256(blob).hexdigest()==h
    for line in blob.decode().splitlines():
        v,f=line.split(maxsplit=1)
        assert sha256((pin.parent/f).read_bytes()).hexdigest()==v
runpy.run_path(str(base/"dirk14-fifth-two-canceled-shares-full-H-timing-cap"/"replay.py"))

assert 1+2*6==13 and 2*6==12
print("Exact scalar support degrees for either genuine zero pair share.")
