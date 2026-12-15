#!/usr/bin/env python3
"""Vertical-projection checks for affine old-pair clock finiteness."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
cz = run_path(str(base / "sdirk16-nonsparse-affine-c-zero.py"))
ap, p = cz["ap"], cz["p"]
correction, old_data = cz["correction"], cz["old_data"]
Ball, one, zero, hull, peval, sep, margin, cover, add, scale, mul = (
    p[k] for k in ("Ball","one","zero","hull","peval","sep","margin","cover",
                   "add","scale","mul")
)
JN = p["prior"]["JN"]
xmul, delta = ap["xmul"], ap["delta"]

def verify():
    O = [[one],[zero,one],[-one,2*one]]
    Q = [[one]]
    for r in O:
        Q = xmul(Q,[scale(r,-1),[one]])
    A0,A1 = (delta([[zero]]+Q,j) for j in (0,1))
    B0,B1 = (delta(Q,j) for j in (0,1))
    D = add(mul(A0,B1),scale(mul(A1,B0),-1))
    aa = cover(D,110)
    assert len(aa)==2
    out=[]
    for a in aa:
        w=peval(A0,a)/sep(peval(B0,a))
        old=[one,a,2*a-1]
        for x in old:
            sep(w-x)
        K,C=old_data(a)
        Q=hull(old)
        gamma=sep(K[2]*(C[1]+one/3))
        px,bx=correction(K,Q,old,JN([zero]+K))
        for z in old:
            Cz=sep(peval(C,z))
            A=1+(z-w-2)*Cz
            out.append(A*(peval(C,w)/gamma*peval(bx,w)-peval(px,w)-w)
                       +peval(px,z)+z-w*Cz)
    assert len(out)==6 and min(map(margin,out))>2*Ball.unit
    print("Affine vertical projection: 2 old-frame boxes and 6 clock-cubic cuts; margin > 2.")

if __name__ == "__main__":
    verify()
