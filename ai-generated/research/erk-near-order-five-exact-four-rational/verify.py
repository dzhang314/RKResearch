#!/usr/bin/env python3
"""Exact rational one-parameter ERK5 approximate-order4 family."""
import sympy as S
from functools import lru_cache
from math import prod
R=S.Rational;t=S.symbols('t')
u=t;v=R(2,5);k=1+t/36;w=1+t*t/144
a=2-5*t+t*t/36;s2=R(1,40)-t*t/5760;chi=R(1,120)-t*t/17280
def Q(x):return S.cancel(x)
U=Q(2-4*u-a);D=Q(v*(v-u)/a)
B=Q((a*(s2-v/24)+(k-v)*U/24)/(k*(k-u)*(k-v)))
E=Q((s2-v/24)/(B*(k-v)));z=Q(chi/(B*D))
rho=Q((3*U+4*u-4*w*(U+u))/U);T=R(1,4)-(u+v)/3+u*v/2
b4=Q(B*rho/(k-w));b3=Q((R(1,8)-w/6-rho*B*E)/((v-w)*D))
b5=Q((T-b4*k*(k-u)*(k-v))/(w*(w-u)*(w-v)))
b2=Q((R(1,2)-b3*v-b4*k-b5*w)/u);b1=Q(1-b2-b3-b4-b5)
F=Q((R(1,6)-b3*D-b4*E)/b5)
l3=Q((k/24-s2)/((k-v)*D));x=Q(D/u);y=Q((E-z*v)/u)
s=Q(B/b5);tt=Q((l3-b4*z)/b5);rr=Q((F-tt*v-s*k)/u)
A=((),(u,),(Q(v-x),x),(Q(k-y-z),y,z),(Q(w-rr-tt-s),rr,tt,s));b=(b1,b2,b3,b4,b5)
@lru_cache(None)
def size(q):return 1+sum(map(size,q))
@lru_cache(None)
def fac(q):return size(q)*prod(map(fac,q))
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    all0=[q for k in range(1,n)for q in trees(k)]
    def part(r,start):
        if r==0:yield ()
        for i in range(start,len(all0)):
            q=all0[i];z=size(q)
            if z<=r:
                for a in part(r-z,i):yield (q,)+a
    return tuple(part(n-1,0))
@lru_cache(None)
def phi(q):
    if not q:return (S.Integer(1),)*5
    return tuple(Q(prod(x))for x in zip(*(av(a)for a in q)))
@lru_cache(None)
def av(q):p=phi(q);return tuple(Q(sum(a*p[j]for j,a in enumerate(row)))for row in A)
def W(q):return Q(sum(x*y for x,y in zip(b,phi(q))))
res=[]
for i in range(1,6):
    for q in trees(i):
        r=Q(fac(q)*W(q)-1)
        if i<=4:assert r==0,(i,q,r)
        else:
            r0=S.limit(r/t**2,t,0)
            res.append(r0);print('grade5 tree',q,'leading residual',r0)
assert max(map(abs,res))==R(1,144)
print('All eight lower-order conditions hold as exact rational identities.')
scaledA=tuple(tuple(S.limit(t*a,t,0)for a in row)for row in A)
scaledb=tuple(S.limit(t*x,t,0)for x in b)
assert scaledA==((),(0,),(-R(2,25),R(2,25)),(1,-1,0),(1,-1,0,0))
assert scaledb==(0,0,0,-1,1)
assert S.limit(B,t,0)==R(1,36)and S.limit(E,t,0)==R(1,2)and S.limit(z,t,0)==R(15,4)
print('Scaled coefficients A,b',scaledA,scaledb,'so tM→1 and δM²→1/144.')
# Sample exact rational evaluations on the positive branch; all computed
# residuals/Caps come from the rational B-series expressions above.
for n in (100,1000,10000,1000000):
    eps=R(1,n);coords=[x.subs(t,eps)for row in A for x in row]+[x.subs(t,eps)for x in b]
    cap=max(1,*map(abs,coords));delta=max(abs((fac(q)*W(q)-1).subs(t,eps))for q in trees(5))
    print('1/t',n,'tM',float(cap/n),'delta/t²',float(delta*n*n),'deltaM²',float(delta*cap*cap))
