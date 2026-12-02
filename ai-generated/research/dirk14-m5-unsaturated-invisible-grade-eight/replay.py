#!/usr/bin/env python3
"""Exact count/rank and pinned fixed scalar leaves for the valid grade-eight cuts."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DIAG = ("dirk14-m5-invisible-between-four-diagonal",
        "423ec405e4165c250037a4f5c2b385864c27d128f63857d8fc59cbaf0bcec204")
MID = ("dirk14-m5-invisible-later-pole-exclusion",
       "7157f3487f5ee7b337e08cfa2fd96a575b8a1007cc8a9259e20395582bd52eeb")
LEAVES = (
    DIAG,
    ("dirk14-m5-invisible-very-late-first-five",
     "3e0bde59929d618688c8da883cc857f1ae3bb26713b91b279b58b0ceb6020d0d"),
    ("dirk14-m5-invisible-between-one-exclusion",
     "ab54094b1a9595c8974ef69a33fb80fa3eadecb6e2197905f347a94dc460240b"),
    ("dirk14-m5-invisible-between-two-three",
     "2a217a3c13c4342af105dce2941a454f0bca1d57c14f8d41b064b0506c491386"),
    ("dirk14-m5-invisible-through-sixth-no-head",
     "27e1546cca67063a24befec3e55857ae6976d9d1f0f5a841d20d8a625cfd7d44"),
)
RANK5 = {202751: ((149266,2685,138613,107842,102429,193017),61235),
         202987: ((30054,161367,72292,138633,142176,117349),197821)}

def pinned(pair):
    name,digest = pair
    script = HERE.parent/name/"replay.py"
    assert sha256(script.read_bytes()).hexdigest() == digest, name
    return script

def rank_five():
    old=runpy.run_path(str(pinned(DIAG)))
    for p,(wanted,prod_wanted) in RANK5.items():
        B,R,g=old["setup"](p)
        out=[]
        pr=1
        for z in R:
            X=[r for r in R if r!=z]
            p5=[0]+B.hull(X)
            a=[(r,g[r]*B.J(p5,r)%p) for r in X]
            d=B.det([[s,r*s,r*r*s,1,r] for r,s in a])
            assert d
            out.append(d)
            pr=pr*d%p
        assert tuple(out)==wanted and pr==prod_wanted
        print(f"{p}: six rank-five matrices {out}; product {pr}",flush=True)

def existing_leaves():
    for pair in LEAVES:
        script=pinned(pair)
        result=subprocess.run([sys.executable,"-B",str(script)],cwd=script.parent,
                              check=True,capture_output=True,text=True)
        print(f"{pair[0]}: {pair[1]}",flush=True)
        print(result.stdout,end="",flush=True)

def later_zero_head():
    old=runpy.run_path(str(pinned(MID)))
    for p in RANK5:
        B,R,W=old["setup"](p)
        P=[1]*7
        for a in permutations(R,5):
            T=old["Tuple"](B,R,W,a)
            P=[u*v%p for u,v in zip(P,old["zero_head"](T))]
        assert P==old["EXPECTED"][p][0]
        print(f"{p}: 720 later zero-head pencils; products {P}",flush=True)

if __name__=="__main__":
    rank_five()
    existing_leaves()
    later_zero_head()
