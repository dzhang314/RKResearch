"""Literal unequal polar Lobatto and origin copies in both real Q(sqrt(5)) embeddings."""
from pathlib import Path
from math import prod
import sys
from sympy import QQ, Rational, sqrt
from sympy.polys.rings import ring

pre=Path(__file__).resolve().parent.parent/"dirk14-eight-old-diffuse-d2-origin-return-prefix"
sys.path.insert(0,str(pre))
from causal import build

K=QQ.algebraic_field(sqrt(5))
o,n=K.one,K.zero
P,t=ring("t",K)


def ev(p,x):
    return sum((a*(x**j if j else o) for (j,),a in p.items()),n)


def jp(p,x):
    return sum((a*x**(j+1)/(j+1) for (j,),a in p.items()),n)


def spec(q,r):
    def eval_r(p):
        assert all(j==0 for i,j in p.monoms())
        return sum((K.from_sympy(Rational(a))*(r**i if i else o)
                    for (i,j),a in p.items()),n)
    d=eval_r(q.denom)
    assert d
    return eval_r(q.numer)/d


def card(xs,x):
    return prod((t-u)/(x-u) for u in xs if u!=x)


def dot(row,xs):
    return sum((a*b for a,b in zip(row,xs)),n)


def literal(xs0,hs0,rows0,ts0,marks0,r):
    xs,hs=[spec(u,r) for u in xs0],[spec(h,r) for h in hs0]
    rows=[[spec(a,r) for a in row] for row in rows0]
    ts,marks=[[P.from_dict({mon:spec(a,r) for mon,a in p.items()})
               for p in qq] for qq in [ts0,marks0]]
    z=xs[-1]
    assert xs==[n,o,r,n,1+r]
    assert hs==[n,o/6,-o/6,o,r/3-o/2]
    assert hs[-1] and hs[3]
    C=prod(t-y for y in [n,o,r,z])
    hx=[sum((card([n,o,r,z],u)*(u**j*h)
             for u,h in zip([n,o,r,z],[hs[i] for i in [0,1,2,4]])),P.zero)
        for j in [1,2]]
    assert not any(jp(p,z) for p in [C,t*C,*hx])

    hnew=-hs[-1]
    donors=[n,o,r,z]
    def action(p):
        return jp(p,z)+hnew*sum((a*ev(ts[j],z) for (j,),a in p.items()),n)
    row=[action(card(donors,u)) for u in donors]
    row.insert(3,n)
    shift=(hnew*ev(marks[0],z)-dot(row,hs))/hs[3]
    row[0]-=shift
    row[3]+=shift
    rows.append(row+[n])
    xs.append(z)
    hs.append(hnew)
    assert rows[-1][-1]==n and hs[-1]!=hs[-2] and hs[-1]+hs[-2]==n

    # A further origin can be the negative of the already-paid live return.
    rows.append([-a for a in rows[3]]+[n,n,n])
    xs.append(n)
    hs.append(-o)
    assert hs[0]+hs[3]+hs[-1]==n
    for i,row in enumerate(rows):
        assert len(row)==i+1
        for j,p in enumerate(ts):
            vals=[u**j if j else o for u in xs]
            assert dot(row,vals)==xs[i]**(j+1)/(j+1)+hs[i]*ev(p,xs[i])
        for j,p in enumerate(marks):
            vals=[(u**j if j else o)*h for u,h in zip(xs,hs)]
            assert dot(row,vals)==hs[i]*ev(p,xs[i])
    assert len(rows)==7


if __name__=="__main__":
    data=build()
    for e in [-1,1]:
        literal(*data,K.from_sympy((3+e*sqrt(5))/2))
    print("Both real polar embeddings: seven literal reverse rows, all six scalar and three marked reads; unequal same-site heights cancel in both repeated groups.")
