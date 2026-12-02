#!/usr/bin/env python3
"""Scoped fourth-opening join: pin checks and branch endpoint receipts."""
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from sys import argv
assert argv[1:] in ([],['direct'])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
def load(suffix):
    n,h=next((n,h) for n,h in pins.items() if n.endswith(suffix))
    return next(r/n/'replay.txt' for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==h).read_text()
assert len(pins)==6
a=load('-three-proper-two-exterior-complete')
b=load('-three-proper-one-exterior-early')
c=load('-three-proper-fourth-copy-no-prior-late-tests')
d=load('-three-proper-fourth-copy-pre-copy-finite')
e=load('-three-proper-fourth-copy-interposed-regular-exclusion')
assert a and '202751' in b and '202987' in b
assert c.count('complete places; base, cubic leading and ratio norms')==2
assert d.count('complete linear/cubic places; base, linear and paid high pivot norms')==2
assert e.count('exact reduced gcd 1:')==2
print("Original fourth opening: eta=2 prior; eta=0 exterior-free; eta=1 early, before copy, between copies, and after repeat all covered.")

