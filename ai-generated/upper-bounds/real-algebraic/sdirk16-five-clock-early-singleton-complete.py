#!/usr/bin/env python3
"""Five-clock sealed SDIRK10: positive moment rank and actual early singleton cuts."""
from math import isqrt
from pathlib import Path
from runpy import run_path


def verify():
    assert __debug__
    sealed = run_path(str(Path(__file__).resolve().with_name("sdirk16-triple-port.py")))
    triple = sealed["triple"]
    triple.setup()
    _, v, w, z, G, R, S = sealed["replay_root"](sealed["packet"]/"root.json")
    B, det = sealed["Ball"], sealed["det"]
    hull, integ, evalp = [sealed[k] for k in ("hull", "integ", "peval")]
    unit = B.unit
    zero, one = B.fromval(0), B.fromval(1)
    assert G.lo > 0
    p = hull([1-G*j for j in (v,w,z)])
    m = [integ(p,j)/G**j for j in range(7)]

    def sep(a):
        assert not a.contains0()
        return min(abs(a.lo),abs(a.hi))

    def floor(all_a):
        return min(sep(a) for a in all_a).bit_length()-1-B.bits

    def ham(a,n):
        return det([[a[i+j] for j in range(n)] for i in range(n)])

    def M(f,k=0):
        assert len(f)+k<=7
        return sum(g*m[j+k] for j,g in enumerate(f))

    def mul(f,g):
        h=[zero]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                h[i+j]+=x*y
        return h

    hur=[ham(m,n) for n in range(1,5)]
    assert all(a.lo>unit>>17 for a in hur)
    arch=triple.mesh(v,w,z,G,R,S)
    assert all(sep(x-y)>unit>>8 for i,x in enumerate(arch) for y in arch[:i])
    oldq=[integ(triple.card(arch,j))*evalp(p,arch[j]) for j in range(3)]
    assert all(sep(u)>unit>>10 for u in oldq)

    low=isqrt(2*unit**2)
    assert low**2<2*unit**2<(low+1)**2
    rt=B(low,low+1)
    four, five = [],[]
    for y in (2-rt,2+rt):
        for z2 in (4-y,2*y-1):
            Q=hull([y,z2])
            mark=[-one,one]
            F=mul(mark,Q)
            four.append(ham([M(Q,k) for k in range(5)],3))
            a=2*(y-1)**2
            b=2*(y-1)*(z2-1)-(z2*z2-4*z2+2)
            C=mul(mark,[b*y-a*z2,a-b])
            five.append(det([[M(F,k) for k in range(3)],
                             [M(F,k+1) for k in range(3)],
                             [M(C,k) for k in range(3)]]))
    out=tuple(map(floor,(hur,oldq,four,five)))
    assert out==(-17,-9,-11,-8)
    print("Five-clock sealed head: H4 and three archived q weights nonzero, margin exponents",out[:2])
    print("Five-clock early singleton exclusion: four four-pool / four five-pool actual h cuts",
          out[2:])



if __name__=="__main__":
    verify()
