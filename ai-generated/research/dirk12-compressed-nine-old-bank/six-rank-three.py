#!/usr/bin/env python3
"""True grade-six residual rank preserving one-row extension of a paid size-six port."""
import sympy as S
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt,lcm
import argparse,json
from pathlib import Path
import early5 as E
x,g,X=S.symbols('x g X'); factor=S.factor

def qt(q):return S.Rational(q.numerator,q.denominator)
def deriv(c,A):
    ag=lambda w:[E.dot(a,w) for a in A]
    defect=lambda j:[v-t**j/j for v,t in zip(ag([t**(j-1) for t in c]),c,strict=True)]
    d,G,H,K=map(defect,range(2,6));assert not any(d) and not G[0] and not G[4] and all(G[1:4])
    L=ag(G); M=ag([v*t for v,t in zip(G,c,strict=True)])
    def ip(v):return factor(S.interpolate([(qt(t),qt(z)) for t,z in zip(c,v,strict=True)],X))
    P=S.prod(X-qt(t) for t in c); B=ip(G); C=ip([v*t for v,t in zip(G,c,strict=True)]); alp=S.expand(B).coeff(X,4);assert alp and S.expand(X*B-C-alp*P)==0
    h,l,k,m=(factor(S.interpolate([(qt(t),qt(z/r)) for t,z,r in zip(c[1:4],v[1:4],G[1:4],strict=True)],x)) for v in (H,L,K,M))
    assert max(S.degree(h,x),S.degree(l,x))<=1
    Y=lambda T:sum(a*S.expand(T).coeff(X,j) for j,a in ((2,1),(3,h),(4,k)))
    I=lambda T:S.integrate(T,X).subs(X,x)
    denom=alp*P.subs(X,x)
    n0=-I(C)+x*I(B)
    n1=(m-x*l)-(Y(C)-x*Y(B))
    eq=factor((I(B)+(Y(B)-l)*g)*denom+(n0+n1*g)*(g-B.subs(X,x)))
    # S-polynomial and signed self diagonal (zero is allowed).
    return B,C,h,l,k,m,denom,n0,n1,eq

def show(c,A):
    B,C,h,l,k,m,de,n0,n1,eq=deriv(c,A)
    for a,b in zip(('B','C','h','l','k','m','d','n0','n1','eq'),(B,C,h,l,k,m,de,n0,n1,eq),strict=True):print(a,factor(b),flush=True)
    pol=S.Poly(eq,g);a,b,c0=pol.all_coeffs();print('disc',factor(b*b-4*a*c0),flush=True)

def to_poly(p):return [Q(z) for z in S.Poly(p,x).all_coeffs()]
def ev(f,s):
    r=Q(0)
    for a in f:r=a+r*s
    return r

def roots(a,b,c):
    if not a:
        if b:yield -c/b
        return
    d=b*b-4*a*c
    if d<0:return
    p=isqrt(d.numerator); q=isqrt(d.denominator)
    if p*p!=d.numerator or q*q!=d.denominator:return
    yield (-b+Q(p,q))/(2*a)
    if p:yield (-b-Q(p,q))/(2*a)

def bounded(H):return sorted({Q(i,j) for j in range(1,H+1) for i in range(-H,H+1) if i and i!=j and E.paid(Q(i,j))},key=lambda a:(max(abs(a.numerator),a.denominator),a))

def extend(c,A,H):
    B,C,h,l,k,m,d,n0,n1,eq=deriv(c,A)
    qe = [to_poly(a) for a in S.Poly(eq,g).all_coeffs()]
    assert len(qe)==3
    cs=E.cards(c)
    p_h,p_k,p_d,p_n0,p_n1=map(to_poly,(h,k,d,n0,n1))
    solutions=0
    for t in bounded(H):
        if t in c:continue
        for z in roots(*(ev(p,t) for p in qe)):
            if not E.paid(z):continue
            diag=(ev(p_n0,t)+z*ev(p_n1,t))/ev(p_d,t)
            if not E.paid(diag):continue
            row=[]
            for f in cs:
                v=E.prim(f,t)+z*(f[2]+f[3]*ev(p_h,t)+f[4]*ev(p_k,t))-diag*ev(f[::-1],t)
                row.append(v)
            row.append(diag)
            if not all(E.paid(v) for v in row):continue
            cand=[r+[Q(0)] for r in A]+[row]; nodes=c+(t,)
            V,R=E.rooted_audit(cand,nodes,7)
            assert R[4]==2 and R[5]==3
            assert E.rank(V[:sum(E.COUNTS[:6])]+[[a**j for a in nodes] for j in range(6)])==6
            print('rank-three extended paid clock',t,'g',z,'diag',diag,'D',lcm(*(v.denominator for r in cand for v in r)), flush=True)
            print('literal',','.join(map(str,row)),flush=True)
            solutions+=1
            yield cand,nodes,R
    print('elapsed quadratic scout:',solutions,flush=True)

if __name__=='__main__':
  p=argparse.ArgumentParser();p.add_argument('--show',action='store_true');p.add_argument('--height',type=int,default=30);p.add_argument('file',nargs='?',default='early5.json');ns=p.parse_args()
  data=json.loads(Path(ns.file).read_text()); c=tuple(map(Q,data['c'])); A=[list(map(Q,r)) for r in data['A']]
  if ns.show:show(c,A)
  else:
    for A,c,R in extend(c,A,ns.height):
        Path('six-rank-three-example.json').write_text(json.dumps(dict(c=list(map(str,c)),A=[list(map(str,r)) for r in A]),separators=(',',':'))+'\n')
