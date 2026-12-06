"""Independent symbolic differentiation, shared-occurrence and finite-bound check."""
from tree_ad import *
import sympy as s
# Nondegenerate signed four-stage rational tableau, not selected for order.
A=((),(Q(1,2),),(Q(-1,3),Q(2,3)),(Q(1,4),Q(-1,5),Q(3,7)));b=tuple(map(Q,['1/5','-1/2','2/7','71/70']))
F=Forward((A,b),5);n=len(b)
X=s.symbols('u:'+str(n+sum(map(len,A))));j=n;Ar=[]
for row in A:
    Ar.append(tuple(s.Rational(str(a))*(1+X[k])for a,k in zip(row,range(j,j+len(row)))));j+=len(row)
br=tuple(s.Rational(str(a))*(1+x)for a,x in zip(b,X))
subs={x:0 for x in X}
@cache
def ext(t):
    v=phi(t);return tuple(sum(a*v[j]for j,a in enumerate(row))for row in Ar)
@cache
def phi(t):
    return tuple(math.prod(v)for v in zip(*(ext(u)for u in t)))if t else (s.Integer(1),)*n
count=0
for order in range(1,6):
    for t0 in trees(order):
        t=canon(t0);w,d,g0=F.response(t,True);v=sum(a*x for a,x in zip(br,phi(t)))
        assert Q(str(v.subs(subs)))==w
        grad=[Q(str(s.diff(v,x).subs(subs)))for x in X]
        assert grad==g0 and sum(map(abs,grad))==d
        count+=1
# A tree with repeated subtrees is included, so relative derivatives of
# repeated occurrences must accumulate before taking their absolute value.
assert count==17
# All spine labels occur in the ordinary enumeration and include its chains.
for p in range(1,10):
    S=spines(p);T={canon(t)for k in range(1,p+1)for t in trees(k)};assert S<=T
    t=()
    for k in range(p):assert t in S;t=(t,)
# Exact finite-perturbation check for a signed rational tableau.
u=Q(1,32);A1=tuple(tuple(a*(1+((-1)**(i+j))*u)for j,a in enumerate(row))for i,row in enumerate(A));b1=tuple(a*(1+((-1)**i)*u)for i,a in enumerate(b))
U=Forward((A1,b1),5);B=Forward(abs_table((A,b)),5)
for order in range(1,6):
    r=(1+u)**order-1-order*u
    for t in map(canon,trees(order)):
        w,d=F.response(t);assert abs(U.weight(t)-w)<=u*d+r*B.weight(t)
print('All 17 exact symbolic derivative checks, spine inclusion and finite relative perturbation checks passed.')
