#!/usr/bin/env python3
"""Cold exact leaf replay and all completed-prefix zero-pool cases."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from subprocess import check_output
import sys

base=Path(__file__).resolve().parent.parent
pins={
 "dirk14-raw-helper-mixed-g-four-proper-cap":"e6ab181e5464c97804fcf3f4e1e3a05d1c0255b8eab8c8e34833498ab7201bb0",
 "dirk14-raw-helper-mixed-g-fifth-square":"c5b93c90a103318456550a13a24fc09d776995858aaab441cb26bde90c81c48b",
 "dirk14-raw-helper-mixed-g-three-zero-event":"10157c6c8e1bd0c0b5b199f28f4c1cb809688c8fdaf1c74148fad323efebdd86",
 "dirk14-raw-helper-mixed-g-early-helper-cap":"b0ede401c84e0c776dfd71e779ffc0b8d41b3b2da204a99d39b9244991e1d927",
}
for name,digest in pins.items():
    d=base/name
    m=d/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==digest
    for line in m.read_text().splitlines():
        h,p=line.split(maxsplit=1)
        assert sha256((d/p).read_bytes()).hexdigest()==h
    assert check_output([sys.executable,"-B","replay.py"],cwd=d)==(d/"expected.txt").read_bytes()
    print(name+" exact replay passed.")

def dispatch(n,zeros):
    assert all(1<=i<=n for i in zeros) and len(zeros)<=2
    k=len(zeros)
    if n<=1:return "early helper"
    if n in (2,3,4):
        if n==2 and k==2:return "double-zero raw P2"
        if k:
            assert 1<=n-k<=3
            return "two distinct zero roots"
        return {2:"two live primitive determinant",3:"three live helper",4:"four live helper ODE"}[n]
    assert n>=5
    if not any(i<=4 for i in zeros):return "fifth square"
    if sum(i<=5 for i in zeros)==2:return "two distinct zero roots"
    z=next(i for i in zeros if i<=4)
    if z<=3:return "two live primitive determinant"
    assert z==4
    return "three live signed zero"

C=Counter(dispatch(n,zs) for n in range(9)
          for k in range(min(2,n)+1)
          for zs in combinations(range(1,n+1),k))
assert sum(C.values())==129
want={"early helper":3,"double-zero raw P2":1,"two distinct zero roots":58,
      "two live primitive determinant":31,"three live helper":1,"four live helper ODE":1,
      "fifth square":24,"three live signed zero":10}
assert C==want,(C,want)
for k,v in sorted(C.items()):print(k+": "+str(v))
print("All 129 completed-prefix patterns dispatched; only the stated restored mixed-D2 fold is excluded.")
