#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy,sys
from flint import arb_mat,ctx
R=Path(__file__).resolve().parents[1]
P=R/"dirk14-diffuse-d2-quintic-released-old-jacobi-nine"
m=P/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="5b2e0d3408f3cff532f7befce8263928582e7bb1501572dcb49d5bb3970aa7d9"
for l in m.read_text().splitlines():
    h,n=l.split(maxsplit=1)
    assert sha256((P/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from scalar_third import scalar,jet
with redirect_stdout(StringIO()) as o:
    O=runpy.run_path(str(P/"replay.py"))
assert o.getvalue()==(P/"expected.txt").read_text()
b,D,cf,z,eta,lam,l4=(O[v]for v in ('b','D','cf','z','eta','lam','l4'))
L=[*jet(z),l4]
K9=[e+lam*m for m,f,c,e,K in O["G"]]
ctx.dps=225
guards=[("-.00554","-.00552"),("-.00322","-.00319"),("-.00708","-.00705"),("-.00311","-.00308")]
for i,(x,(a,b0)) in enumerate(zip([O['XA'],O['X10'],O['XB'],O['X11']],guards),1):
    _,(_,_,l,_,A,_)=scalar(D(z),D(eta),D(x),cf)
    l=l.x
    A=[tuple(v.x for v in r)for r in A]
    H=arb_mat([[l*m+e,k,t,-ll,l*f-c]for (m,f,c,e,k),t,ll in zip(A,K9,L)])
    assert b(a)<H.det()<b(b0)
    print(f"Receiver {i}: actual head-independent tenth augmented determinant strictly negative.")
print("No separated tenth for any earlier head or old-proper assignment in this fixed scalar-nine and full grade-nine chart.")
