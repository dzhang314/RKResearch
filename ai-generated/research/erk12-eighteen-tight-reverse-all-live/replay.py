"""Exact arithmetic for tightly-ranked real ERK12 equality."""
from itertools import combinations
from math import prod

def mul(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            h[i+j]+=x*y
    return h

def eval_mod(v,x,p):
    return sum(c*pow(x,i,p) for i,c in enumerate(v))%p

def prim(v,k,x,p):
    return sum(c*pow(i+k+1,-1,p)*pow(x,i+k+1,p)
               for i,c in enumerate(v))%p

def factor(roots):
    v=[1]
    for x in roots:
        v=mul(v,[-x,1])
    return v

d5=[-42,840,-5040,12600,-13860,5544]
roots=[2,9,22,35,42]
assert d5[-1]%43 and all(eval_mod(d5,v,43)==0 for v in roots)
vals=[]
for a,b in combinations([0]+roots,2):
    for t in roots+[1]:
        if t in (a,b):
            continue
        for x in roots+[1]:
            v=factor([a,b,t])
            vals.append(sum(prim(v,k,x,43)**2 for k in (1,2))%43)
assert len(vals)==390 and prod(vals)%43==5
print("endpoint quadratic: all 390, unscaled product 5 mod 43")
print("endpoint 60-cleared product:", (prod(vals)*pow(60,2*len(vals),43))%43)

j5=[-6,105,-560,1260,-1260,462]
p=2267
roots=[412,790,1234,1300,1419]
assert j5[-1]%p and all(eval_mod(j5,v,p)==0 for v in roots)
vals=[]
for x in roots:
    for m in (2,3):
        for f in combinations([v for v in roots if v!=x],m):
            v=factor(f)
            vals.append(sum(prim(v,k,x,p)**2 for k in (1,2))%p)
assert len(vals)==50 and prod(vals)%p==119
print("origin fixed: all 50, unscaled product 119 mod 2267")
print("origin 60-cleared product:", (prod(vals)*pow(60,2*len(vals),p))%p)

import sympy as s
X,Z,x,A=s.symbols("X Z x A")
def J5(t):
    return sum(c*t**i for i,c in enumerate(j5))
def J6(t):
    return 1716*t**6-5544*t**5+6930*t**4-4200*t**3+1260*t**2-168*t+7
assert s.gcd(J5(X),J6(X))==1
N,r=s.div(J5(x)*J6(X)-J6(x)*J5(X),X-x,X)
assert r==0
T=s.Poly(N,x,X).primitive()[1].as_expr().subs(X,x*Z).expand()
modes=[
    Z**2-s.Rational(6,5)*Z+s.Rational(3,10),
    Z**3+A*Z**2-s.Rational(6,5)*(A+1)*Z+s.Rational(3,10)*A+s.Rational(2,5),
]
for m,P in enumerate(modes,2):
    terms=s.Poly(P,Z).terms()
    assert all(s.expand(sum(c/s.Integer(j+k+1) for (j,),c in terms))==0 for k in (1,2))
    E=[]
    for g in s.Poly(s.rem(T,P,Z),Z).all_coeffs():
        g=s.Poly(g,A,x).clear_denoms()[1].primitive()[1]
        g=s.cancel(g.as_expr()/x**min(j for (_,j),_ in g.terms()))
        E.append(g)
    if m==2:
        assert [s.degree(f,x) for f in E]==[9,10]
        assert s.gcd(*E)==1
    else:
        RR=[s.Poly(s.resultant(f,g,A),x).primitive()[1] for f,g in combinations(E,2)]
        assert [r.degree() for r in RR]==[51,54,57]
        G=s.gcd(s.gcd(RR[0],RR[1]),RR[2]).monic()
        assert G==s.Poly(x**9 * J5(x)**3,x).monic()
    print("origin variable pencil: exact degree",m,"eliminated")
