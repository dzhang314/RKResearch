"""Exact polynomial ingress and outward persistence of all physical scalar guards."""
from pathlib import Path
import sys
from itertools import combinations
from flint import arb,fmpq,ctx
P=Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-multiradius'
sys.path.insert(0,str(P))
from root_box import certify
sys.path.pop(0)
from asym import shape,data,even_direction,PolyOps

ctx.prec=320
q=fmpq
order=[6,2,4,5,3,7,1,8,0]
Z,O=arb(0),arb(1)
nz=lambda x:x>0 or x<0

def exact():
    A=PolyOps(q(0),q(1),bool)
    B=[-q(1),q(0),q(1)]
    E=list(map(q,("1/21","0","-2/3","0","1")))
    assert even_direction(A)==E+[q(0)]*4
    for i in range(3):
        e=even_direction(A,tuple(i==j for j in range(3)))
        assert e[2*(i+2)]==1 and all(not v for v in e[2*(i+2)+1:])
        assert all(not A.mom([q(0)]*j+A.mul(B,e))for j in range(3))
    F=A.mul(B,E)
    assert all(not A.mom([q(0)]*j+F)for j in range(3))
    assert A.mom([q(0)]*4+F)==q(-128,72765)
    print("Exact even deformation leaves all three hull moments and changes scalar U^15 defect by -128 sigma/72765.",flush=True)

def guard():
    _,_,_,m=certify()
    a,b,c,d=[x.v for x in m[:4]]
    rad=q(1,10**18)
    sigma=arb(0,rad)
    K,H,δ=shape(a,b,c,sigma,Z,O,nz)
    assert δ>0 and δ<1
    lifts=[-x.sqrt()for x in (d,c,a,b)]+[Z]+[x.sqrt()for x in (b,a,c,d)]
    B=[]
    dr=[i*u for i,u in enumerate(H)if i]
    def fact(x):
        Y=x*x
        return x*(Y-a)*(Y-b)*(Y-c)*(Y-δ)+sigma*(Y*Y-2*Y/3+O/21)
    for r in lifts:
        mid=r.mid().fmpq()
        t=q(1,10**16)
        x,y=arb(mid-t),arb(mid+t)
        v=arb(mid)+arb(0,t)
        assert fact(x)*fact(y)<0 and nz(K.val(dr,v))
        B.append(v)
    assert all(x<y for x,y in zip(B,B[1:]))
    assert all(x>-1 and x<1 for x in B)
    roots=[B[i]for i in order]
    u,dd,M,R,k,H0=data(K,H,roots)
    assert u>0 and u<1
    assert all(nz(u-w)for w in B)
    old=(arb(q(3,5)).sqrt(),-arb(q(3,5)).sqrt(),arb(q(1,5)),arb(q(3,5)))
    assert all(nz(v-t)for v in B+[u]for t in old)
    x=(1-u)/2
    assert nz(x*(x-1)*(4*x-3)*(5*x-2)*(5*x-1))
    dp=[j*v for j,v in enumerate(H0)if j]
    assert all(K.check(k(v)/K.check(K.val(dp,v))).abs_lower()>arb(q(1,100))
               for v in [-O,O]+B)
    assert any(nz(v)for v in R)
    assert nz(K.val(R,B[0])) and nz(K.val(R,u))
    print("Uniform 9 simple real moving clocks, all literal weights, old/helper separation, restore and co-site pivots for |sigma|<=10^-18.",flush=True)
    return roots,u

if __name__=="__main__":
    exact()
    guard()
