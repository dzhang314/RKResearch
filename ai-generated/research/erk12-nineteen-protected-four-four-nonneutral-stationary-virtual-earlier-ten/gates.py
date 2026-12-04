"""Scalar clocks are in units of c3; all gates stay in the original fixed field."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] /
        'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K, roots, monic, ev, J, mod
from polynomial import P0,T,ONE,ZERO
def invmod(a,g):
    u,v=ZERO,ONE
    while a:
        s,r=g.div(a);g,a=a,r;u,v=v,u-s*v
    assert g.degree()==0
    return u/g.c[0]
def primitive(f):return P0([0]+[v/(k+1) for k,v in enumerate(f.c)])
def det(M):
    if not M:return ONE
    return sum((v if i%2==0 else -v)*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,v in enumerate(M[0]))
def gates(a,e):
    t=a/2; B=e/t; F=P0(monic(s for s in roots if s!=a and s!=e))
    p=P0([v*t**k for k,v in enumerate(F.c)])/F(t)
    H=p-T**2*(2-T);D=T**2*(T-2)**2;JD=primitive(D)
    psi=(JD*invmod(p,H)).div(H)[1]
    q8,rem=(JD-p*psi).div(H);assert not rem and q8.degree()==2
    assert q8.gcd(H*T*(T-2)*(T-B)*p)==ONE
    q9=q8-(B-T)*(T-2);assert q9.degree()==2
    G=T*(T-2)*(T-B);fs=[G,T*G,T*T*G,(T-2)*p,T*(T-2)*p]
    rhs=[primitive(f)(B) if k<3 else K(0) for k,f in enumerate(fs)]
    coef=[list(f.div(H)[1].c) for f in fs]
    M=[[P0(row[i] if i<len(row) else 0) for i in range(3)]+[f,P0(r)]
       for row,f,r in zip(coef,fs,rhs)]
    g,rem=det(M).div(H);assert not rem and g.degree()==2
    assert g.gcd(q8)==g.gcd(q9)==ONE
    return H,q8,q9,g
