#!/usr/bin/env python3
"""Recheck the pinned forward finite obstruction and the fixed prefix guards."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from os import environ,pathsep
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOTS=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep)]
P=dict(line.split("\t") for line in (HERE/"PINNED.tsv").read_text().splitlines()[1:])
def folder(name):
    z=next(r/name for r in ROOTS if (r/name/"SHA256SUMS").is_file()
            and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==P[name])
    for row in (z/"SHA256SUMS").read_text().splitlines():
        digest,path=row.split(maxsplit=1)
        assert sha256((z/path.removeprefix("*")).read_bytes()).hexdigest()==digest
    return z
def run():
    source=folder("dirk14-m5-offgrid-singleton-correction-exclusion")/"replay.py"
    spec=spec_from_file_location("fixed_scalar",source)
    b=module_from_spec(spec)
    spec.loader.exec_module(b)
    for p in (202751,202987):
        roots,half=b.fixed_roots(p)
        M=[1]*5
        for nodes in permutations(roots):
            for k in range(1,6):
                f=b.product(([-y,1] for y in (0,*nodes[:k])),p)
                val=b.primitive(f,nodes[k-1],p)
                assert val
                M[k-1]=M[k-1]*val%p
        print(f"{p}: ordered half-knot product {half}; anchored prefix products {M}.",flush=True)
    fw=folder("dirk14-m5-two-two-zero-pool-full-fourth-exclusion")
    subprocess.run([sys.executable,"-B","replay.py"],cwd=fw,check=True)
if __name__=="__main__":run()
