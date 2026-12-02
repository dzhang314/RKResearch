#!/usr/bin/env python3
"""The literal moved quartic old bank on the same scalar/eighth real branch."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from sympy import Rational as Q

R=Path(__file__).resolve().parents[1]
def load(name,sha,namespace):
    p=R/name
    m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==sha
    for l in m.read_text().splitlines():
        h,f=l.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==h
    s=spec_from_file_location(namespace,p/"replay.py")
    out=module_from_spec(s)
    s.loader.exec_module(out)
    return out

old=load("dirk14-eight-old-quartic-moving-boole",
         "340a066f216557d9fd864b6bcdeff07851341f84b965c8ce7fb566e5dd2690b2","real_old")
late=load("dirk14-eight-old-quartic-null-scalar-eight",
          "6cafc05de5c4ba7d431e08c61d21a87e0d34fcae9465c0d270f67235eadb9295","real_reverse")

def joined():
    r=Q(249,1000)
    e=old.build(r,-1)
    a,s,ax,bx,rho,test=old.orientation(r)
    late.ctx.dps=210
    assert 0 in late.old.real(e.K.to_sympy(e.a))-a
    def data():
        return s,a,ax,bx,e.K,e.z,e.c,e.Dec,e.sig,e.F
    # Override only the old-data producer of the manifest-pinned scalar
    # verifier. Its actual row formulas, 72 comparisons and all tubes are unchanged.
    restore=late.old.old_scale
    late.old.old_scale=data
    try:
        out=late.certify()
    finally:
        late.old.old_scale=restore
    xs,bw=out[7],out[8]
    assert all(abs(x-y)>late.b("1/200") for j,x in enumerate(xs) for y in xs[:j])
    assert all(abs(w)>late.b("1e-7") for w in [bw[1]/2,*bw])
    print("All scalar sites have separation >1/200 and all physical masses have magnitude >1e-7.")
    print("Actual moved r=249/1000, lower old eighth embedding and same literal scalar/reverse verifier.")
    print("New z and eta:",out[2].str(16),out[3].str(14))
    print("Dual receiver tests and ordinary order above the listed rooted prefix are not claimed.")
    return out

if __name__=="__main__":
    joined()
