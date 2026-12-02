#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import ctx

R=Path(__file__).resolve().parents[1]
def load(name,want,outname):
    D=R/name;M=D/"SHA256SUMS"
    assert sha256(M.read_bytes()).hexdigest()==want
    for l in M.read_text().splitlines():
        h,f=l.split(maxsplit=1)
        assert sha256((D/f).read_bytes()).hexdigest()==h
    with redirect_stdout(StringIO()) as cap:
        A=runpy.run_path(str(D/"replay.py"))
    if outname=="expected.txt":
        assert cap.getvalue()==(D/outname).read_text()
    else:
        # Reuse the pinned helper without running the legacy __main__ entrypoint.
        assert callable(A["old_guard"])
    return A
A=load("dirk14-diffuse-d2-direct-signed-degree-five-old-pairs",
       "c5517de2d4f287c9978b7163bdff8840c0bf8702c349bc5e89064fc57f1d1dae","expected.txt")
Z=load("dirk14-null-restore-fourth-delay-eight",
       "68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2","replay.txt")
ctx.dps=245
B,P,di=A["B"],A["P"],A["di"]
ranges=[
    [("2.3668","2.3670"),(".6393",".6396")],
    [(".1312",".1316"),("-.1561","-.1557")],
    [("1.4851","1.4855"),(".7606",".7610")],
    [("-.1549","-.1545"),(".8331",".8336")],
]
n=0
for (lo,hi),e in A["ints"]:
    assert e==1
    s=B(lo).union(B(hi));D=P(di)(s);assert D>0
    p=(s-D.sqrt())/2,(s+D.sqrt())/2
    for a,b in (p,p[::-1]):
        sc=1-b
        assert sc>0
        c=(1-a)/sc
        for sign,(l,r) in zip((-1,1),ranges[n]):
            def branch(f,l0,r0,k):
                assert (l0,r0)==("1.54","1.555") and f.degree()==2
                assert 0 not in f[2]
                disc=f[1]**2-4*f[0]*f[2]
                assert disc>0
                zz=(-f[1]+sign*disc.sqrt())/(2*f[2])
                assert B(l)<zz<B(r) and 0 not in f.derivative()(zz)
                assert 0 in f(zz)
                return zz
            old=FunctionType(Z["old_guard"].__code__,{**Z["old_guard"].__globals__,"root":branch})
            z=old(c,sc,[])
            assert B(l)<z<B(r)
        n+=1
assert n==4
print("All four labeled nonpolar degree-five pairs admit both literal old dirty branches; live local 72 components and 200 rooted profiles at all eight.")
print("Old banks only. No signed late attachment, future restore divisors or ordinary-order claim.")
