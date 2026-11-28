"""Exact projective rank-root formulas over the shared projection curve."""
from pathlib import Path
import sys
from math import lcm
from sympy import Poly, symbols, subresultants, ZZ
from flint import fmpq_mpoly_ctx

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors'))
from projection_factors import *
def coeff(P,k):
    return CZs.from_dict({(i,j,0):v for (i,j,z),v in P.to_dict().items() if z==k})
def forms(R,F):
    R0,P,guards,sc=build()
    assert R==R0
    u,v,r0,r1,r2=sc[-5:]
    de=a-b
    Cb=[r0,r1/de,r2,u+v]
    graph=[sc[i] for i in (3,4,5,6)]
    m0,m1,m2,m3=graph
    d=[shape(ip(x.n)).degrees()[2] for x in [m0/de,m1,m2/de,m3,*Cb]]
    assert d==[2,3,2,3,4,3,4,4]
    E0=m0*r2**2-(m2*r2-m3*r1)*r0
    E1=m1*r2**2-m3*r2*r0-(m2*r2-m3*r1)*r1
    for E,Q in [(shape(ip(E0.n),odd=True),R[1]),(shape(ip(E1.n)),R[2])]:
        g,r=divmod(E,Q)
        assert not r and g.is_constant() and g
    assert F.degrees()==(7,6,0)
    raw=list(map(lambda x:shape(ip(x.n)),Cb))
    var=symbols('H s z')
    to=lambda P:Poly.from_dict({x:int(c) for x,c in P.to_dict().items()},var,domain=ZZ).as_expr()
    ff=fmpq_mpoly_ctx.get(('H','s','z'),'lex')
    xp=lambda q:ff.from_dict({k:int(c) for k,c in Poly(q,*var,domain=ZZ).terms()})
    FQ=ff.from_dict(F.to_dict())
    def RQ(q):
        p=xp(q)%FQ
        d=lcm(*(int(c.denominator) for c in p.to_dict().values()))
        return CZs.from_dict({k:int(c*d) for k,c in p.to_dict().items()}).primitive()[1]
    LL=[]
    for i,j in [(1,2),(3,2),(3,1)]:
        ss=[RQ(q) for q in subresultants(to(raw[i]),to(raw[j]),var[2])]
        c=[p for p in ss if p]
        g=c[-1]
        assert g.degrees()[2]==1
        for t in [R[0],*raw]:
            assert not (ff.from_dict(g.resultant(t,'z').to_dict())%FQ)
        print('projective rank line',i,j,g.degrees(),flush=True)
        LL.append(g)
    assert [l.degrees() for l in LL]==[(5,7,1),(9,10,1),(7,7,1)]
    return raw,LL
