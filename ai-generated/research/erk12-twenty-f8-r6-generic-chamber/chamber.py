"""Uniform old-bank exclusion on a nonempty two-dimensional positive real mesh box."""
from pathlib import Path
import sys
import json
from flint import arb
base=Path(__file__).resolve().parents[1]/"erk12-twenty-f8-r6-generic-match"
sys.path.insert(0,str(base))
from geometry import B,rq,one,zero,nz,system,p4,p5
from match import inspect_old,cardinal

def main():
    assert (base/"center.json").exists()
    q=list(map(rq,json.loads((base/"center.json").read_text())))
    rd=rq("1e-11")
    # The two free labels may vary independently in this closed rectangle.
    free=rq("1e-14")
    y=[arb(w,free if i<2 else rd)for i,w in enumerate(q)]
    x,e,z,nu,k,F=system(y,True)
    def N(u):
        return (u-z)*p5(u)+e*p4(u)
    for w in q[2:]:
        assert N(arb(w-rd))*N(arb(w+rd))<0
    assert all(z0.contains(w-(free if i<2 else rd)) and z0.contains(w+(free if i<2 else rd))
               for i,(w,z0) in enumerate(zip(q,y,strict=True)))
    assert all(0<a<1 and nz(p5(a))for a in y)
    assert all(abs(u-v)>B("1/30")for i,u in enumerate(y) for v in y[i+1:])
    assert nz(e) and nz(1+44*e/7) and nz(k)
    masses=cardinal(x+[zero,one])
    assert all(w>0 for w in masses)
    assert all(nz(w-B("1/42"))for w in masses[-2:])
    print("All four complementary real node brackets certified uniformly on the free 1e-14 rectangle.")
    print("Positive eight-site degree-eleven quadrature and both live square masses throughout.")
    inspect_old(y,nu)

if __name__=="__main__":
    main()
