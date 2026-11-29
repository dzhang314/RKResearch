"""Exceptional t=3/4 continuation; Python FLINT 0.9.0."""
from pathlib import Path
from itertools import combinations
from math import prod
import runpy

assert __debug__
g=runpy.run_path(str(Path(__file__).resolve().parents[1] /
                    "erk11-quadratic-consecutive-clean-slope" / "replay.py"))
F,P,PC=(g[k] for k in ("F","P","PC"))
one,spec,monic,roots,ev=(g[k] for k in ("one","spec","monic","roots","ev"))
A0,E,N,a0,a1=(g[k] for k in ("A0","E","N","a0","a1"))
arb,arb_poly,calc_poly,it,ip=(g[k] for k in ("arb","arb_poly","poly","it","ip"))
ctx=g["ctx"]
Yn=g["Yn"]
G=4*N-3*E
R75=P([-F(3,4),1])
quad=P([2,-F(8,3),1])
z=P([0,1])
assert one(spec(G,0,F(3,4)),1).gcd(one(spec(A0,0,F(3,4)),1))==R75
axes=[]
for j,p in enumerate((quad**4,z**8)):
    u=one(G.resultant(A0,1-j),j)
    assert u.degree()==60
    v,rem=divmod(monic(u),R75**8*p)
    assert not rem and v.degree()==44 and v.gcd(v.derivative())==1
    axes.append(v)
print("Exceptional t=3/4: exact degree-60 projections, residual squarefree degree 44 on each axis.")
ctx.prec=512
rr=roots(axes[0]);yy=sorted(roots(axes[1])+[arb(F(3,4))],key=lambda a:a.mid())
assert len(rr)==4 and len(yy)==5
assert all(a<b for a,b in zip(yy,yy[1:]))
boxes=[]
for i,r in enumerate(rr):
    for j,y in enumerate(yy):
        if any(not ev(p,r,y).contains(0) for p in (G,A0)):
            continue
        ee,nn=ev(E,r,y),ev(N,r,y)
        assert not ee.contains(0)
        t=F(3,4);v=1-t*y;th=1-y
        q=12*(2*r-3+2*y)*Yn**2+3*ee*Yn-nn*y
        assert q.degree()==2 and not q[2].contains(0)
        disc=q[1]**2-4*q[0]*q[2]
        assert disc>0
        ra,rb=[(-q[1]+d*disc.sqrt())/(2*q[2]) for d in (-1,1)]
        hw=q*calc_poly([arb(0),arb(1),r,th,v])
        m=[it(hw,k) for k in range(4)]
        d=m[0]*m[2]-m[1]**2
        assert not d.contains(0)
        si=(m[0]*m[3]-m[1]*m[2])/d
        slope=ev(a0,r,y)
        assert not slope.contains(0)
        s=ev(a1,r,y)/slope;u=si-s
        xs=[arb(0),r,s,u,v,th,arb(1),ra,rb]
        assert all(not (a-b).contains(0) for a,b in combinations(xs,2))
        Kx=[it(calc_poly(xs[:k]+xs[k+1:])) for k in range(9)]
        assert all(not a.contains(0) for a in Kx)
        ws=[Kx[k]/prod(a-b for b in xs[:k]+xs[k+1:]) for k,a in enumerate(xs)]
        d0=Kx[1]*(-ip(q,2)(r))/r
        d1=(Kx[2]*(r*ip(q,1)(s)-ip(q,2)(s))/s-d0)/(s-r)
        f=[x*(d0+d1*(x-r))/k for x,k in zip(xs,Kx)]
        val=sum(w*h*h for w,h in zip(ws,f))
        assert not val.contains(0)
        print(f"t=3/4 box ({i},{j}): paid square {val.str(15)}.")
        boxes.append((i,j))
assert boxes==[(0,4),(1,3),(2,2),(3,1)]
print("Four calibrated real boxes fail the paid square; all 16 others fail a projection equation.")
