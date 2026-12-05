#!/usr/bin/env python3
"""Unrestricted rational five-stage approximation with limiting product 5/1152."""
import sympy as S
from math import prod
from functools import lru_cache
R=S.Rational;t=S.symbols('t');K=R(1,36)
u=t;v=R(2,5);k=1+K*t;w=S.Integer(1)
a=2-5*t+K*R(5,8)*t*t;s2=R(1,40)-K*t*t/256;chi=R(1,120)-K*t*t/768
m0=S.Integer(1);m1=R(1,2);m2=R(1,3)+K*R(119,4608)*t*t;md=R(1,6)+K*R(5,192)*t*t
m3=R(1,4);mCd=R(1,8)+K*R(49,9216)*t*t;mu=R(1,24)+K*t*t/256
Q=S.cancel
p0=Q(m2-u*m1-a*md);q0=Q(m3-u*m2-a*mCd)
# Define the remaining lower-order moment to impose rho=-1 exactly.
mA2=Q(p0-q0+u*md+a*mu)
U=Q(24*(mA2-u*md-a*mu));rho=Q(24*(q0-w*p0)/U);assert rho==-1
assert S.limit((mA2-R(1,12))/t**2,t,0)==-K/128
D=Q(v*(v-u)/a);B=Q((a*(s2-v*mu)+(k-v)*U/24)/(k*(k-u)*(k-v)))
E=Q((s2-v*mu)/(B*(k-v)));z=Q(chi/(B*D));T=Q(m3-(u+v)*m2+u*v*m1)
b4=Q(B*rho/(k-w));b3=Q((mCd-w*md-rho*B*E)/((v-w)*D))
b5=Q((T-b4*k*(k-u)*(k-v))/(w*(w-u)*(w-v)))
b2=Q((m1-b3*v-b4*k-b5*w)/u);b1=Q(m0-b2-b3-b4-b5)
F=Q((md-b3*D-b4*E)/b5);l3=Q((k*mu-s2)/((k-v)*D))
x=Q(D/u);y=Q((E-z*v)/u);s=Q(B/b5);a53=Q((l3-b4*z)/b5)
a52=Q((F-a53*v-s*k)/u)
A=((),(u,),(Q(v-x),x),(Q(k-y-z),y,z),(Q(w-a52-a53-s),a52,a53,s))
b=(b1,b2,b3,b4,b5)
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    all0=[t for k in range(1,n)for t in trees(k)]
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
def weight(q):return Q(sum(x*y for x,y in zip(b,phi(q))))
# Verify all eight prescribed lower moments exactly (not all equal targets).
c=((),);d=(c,)
chosen=[((),m0),(c,m1),(((),()),m2),(d,md),(((),(),()),m3),(((),c),mCd),
        ((((),()),),mA2),((d,),mu)]
for q,e in chosen:assert Q(weight(q)-e)==0,(q,e)
assert Q(weight((((),c),))-s2)==0 and Q(weight((((c,),),))-chi)==0
rates=[]
for n in range(1,6):
    for q in trees(n):
        r=Q(fac(q)*weight(q)-1);lim=S.limit(r/t**2,t,0);assert lim.is_finite
        rates.append(lim);print(n,q,lim)
assert max(map(abs,rates))==R(5,1152)
scaledA=tuple(tuple(S.limit(t*x,t,0)for x in row)for row in A)
scaledb=tuple(S.limit(t*x,t,0)for x in b)
assert scaledA==((),(0,),(-R(2,25),R(2,25)),(1,-1,0),(1,-1,0,0))
assert scaledb==(0,0,0,-1,1)
print('Scaled A,b',scaledA,scaledb,'so tM→1 and δM²→5/1152.')
for n in (100,1000,10000,1000000):
    eps=R(1,n);cap=max(1,*[abs(x.subs(t,eps))for x in [x for row in A for x in row]+list(b)])
    delta=max(abs((fac(q)*weight(q)-1).subs(t,eps))for k in range(1,6)for q in trees(k))
    print('1/t',n,'tM',float(cap/n),'delta/t²',float(delta*n*n),'deltaM²',float(delta*cap*cap))
