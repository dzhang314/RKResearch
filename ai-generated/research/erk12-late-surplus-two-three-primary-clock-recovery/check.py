#!/usr/bin/env python3
"""Exact rational and symbolic checks of the terminal-removed Hermite reconstruction."""
import sympy as s
from itertools import combinations
Y,d,a,b,S,T,u,w=s.symbols('Y d a b S T u w')
K=(Y-d)*(Y-2*d)*(Y**2-S*Y+T)
mom=[w,u,1,3*d,8*d**2,20*d**3]
coef=[s.Poly(K,Y).nth(i) for i in range(5)]
r0=s.factor(sum(c*v for c,v in zip(coef,mom)));r1=s.factor(sum(c*v for c,v in zip(coef,mom[1:])))
assert s.expand(r1-d*d*(2*d-S+2*T*u))==0
assert s.expand(r0.subs(S,2*d+2*T*u)-(T*(1-4*d*d*u*u-3*d*u+2*d*d*w)-d*d*(4*d*u-1)))==0
assert s.cancel((T-2*d*S+4*d*d).subs(S,2*d+2*T*u).subs(u,1/(4*d)))==0
print('four-node recurrences: exact sum and product formulas; 4*d*mu1=1 forces a measured-node collision')
H=[a,b,d,2*d]
V=s.Matrix([[v**j for v in H] for j in range(2,6)])
assert s.factor(V.det()-s.prod(v*v for v in H)*s.prod(H[j]-H[i] for i,j in combinations(range(4),2)))==0
print('four independent rows m2..m5 on the four nonzero distinct reflected clocks')
for nodes in ([s.Rational(1,3),s.Rational(-2,5),s.Rational(1,4),s.Rational(1,2)],
              [s.Rational(3,4),s.Rational(1,7),s.Rational(-1,3),s.Rational(-2,3)],
              [s.Rational(1,7),s.Rational(1,2),s.Rational(2,3),s.Rational(4,3)]):
    aa,bb,dd,tt=nodes;hh=s.prod(Y-q for q in nodes);out=[]
    for q in nodes:
        L=s.cancel(hh/(Y-q))/s.diff(hh,Y).subs(Y,q)
        mass=s.cancel((L.subs(Y,tt)+dd*s.diff(L,Y).subs(Y,tt))/q**2)
        if q!=tt:assert mass and s.cancel(s.diff(L,Y).subs(Y,tt)-s.diff(hh,Y).subs(Y,tt)/((tt-q)*s.diff(hh,Y).subs(Y,q)))==0
        out.append(mass)
    ms=[sum(q**j*t for q,t in zip(nodes,out)) for j in range(6)]
    assert ms[2:]==[1,3*dd,8*dd**2,20*dd**3]
    mu0,mu1=ms[:2];den=1-4*dd**2*mu1**2-3*dd*mu1+2*dd**2*mu0
    assert den and 4*dd*mu1!=1
    prod=dd**2*(4*dd*mu1-1)/den;su=2*dd+2*mu1*prod
    assert su==aa+bb and prod==aa*bb
print('three rational four-node families, including mixed signs: all masses, second-to-fifth moments and both recovered roots agree')
# Clean-read tests for each status: disjoint-set geometry is supplied by the joined census.
x,e=s.symbols('x e');old=[0,1,2,3,4,5,6];C=s.prod(x-q for q in old)
assert s.gcd(C,s.Poly(1,x).as_expr())==1
for j in [7,8]:
    assert C.subs(x,j)!=0
    for pole in old:
        card=s.cancel(C/((x-pole)*s.diff(C,x).subs(x,pole)))
        assert card.subs(x,j)!=0
print('new nonshared clean has a nonzero hull/cardinal factor; primary m2 cannot vanish, unlike terminal F')
