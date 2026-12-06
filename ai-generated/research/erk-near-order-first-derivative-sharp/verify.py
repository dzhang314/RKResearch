#!/usr/bin/env python3
"""Exact replay for sharp H1 at p5/p6 and even-order cross-pole cancellation."""
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import sympy as S
from math import factorial

# Fifth-order exact pair isolation and ideal triangle integral.
X,Y,u,a,w,x=S.symbols('X Y u a w x')
P=Y*(X-x)*((a-u)*(X-a)-(w-a)*(Y-u))
clocks=[0,u,a,w,x]
for i in range(5):
    for j in range(i):
        val=S.expand(P.subs({X:clocks[i],Y:clocks[j]},simultaneous=True))
        target=u*(w-x)*(a-u)*(w-a) if (i,j)==(3,1) else 0
        assert S.expand(val-target)==0
P0=P.subs({u:0,w:1,x:1})
ideal=S.integrate(S.integrate(P0,(Y,0,X)),(X,0,1))
assert S.expand(ideal-(5*a*a-5*a+2)/120)==0
assert S.expand(4*(5*a*a-5*a+2)-(1+a)**2-(19*(a-S.Rational(11,19))**2+S.Rational(12,19)))==0
print('p5: exact one-edge isolation, positive normalized triangle integral verified.')

# General even highest-cross mask and beta integral.
r,d=S.symbols('r d')
L=a*d*(X-a)*(X-d)-d*(1-a)*X*Y+(1-a)*(1-d)*Y*Y+(1-a)*(d*d-a+a*d)*Y
for xx,yy in ((a,0),(d,0),(d,a),(1,a),(1,d)):
    assert S.expand(L.subs({X:xx,Y:yy}))==0
assert S.expand(L.subs({X:1,Y:0})-a*d*(1-a)*(1-d))==0
s=2*r+1
mom={(0,0):1,(1,0):(r+1)/s,(0,1):r/s,(2,0):(r+1)*(r+2)/(s*(s+1)),
     (1,1):r*(r+2)/(s*(s+1)),(0,2):r*(r+1)/(s*(s+1))}
EL=sum(c*mom[k]for k,c in S.Poly(L,X,Y).terms())
assert S.cancel(EL.subs(d,S.Rational(1,2))-(a-1)*(2*a*r*r+a*r-a-r*r)/(4*(r+1)*(2*r+1)))==0
print('Even orders: exact quadratic isolation and beta target factor verified.')

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
if not (ROOT/'erk-near-order-balanced-hermite-confluent').exists():
    ROOT=HERE.parents[1]/'rk-main'/'ai-generated'/'research'
BASE=ROOT/'erk-near-order-balanced-hermite-confluent'
spec=importlib.util.spec_from_file_location('balanced_extension',BASE/'extensions'/'verify.py')
ext=importlib.util.module_from_spec(spec);spec.loader.exec_module(ext)

def construct_even(p):
    r=(p-2)//2;s=r+1;a=S.Rational(r*r,2*r*r+r-1);d=S.Rational(1,2)
    A,b,C,e=ext.tail_one_split(r,s,a,d)
    T=S.eye(p);o=r+1
    for i in range(s):
        for j in range(s):T[o+i,o+j]=0
    T[o,o]=1
    for k in range(s-1):
        if k==0:T[o+k+1,o]=1
        else:T[o+k+1,o+k]=1
        T[o+k+1,o+k+1]=1-d
    A,b=T*A*T.inv(),b*T.inv()
    assert A[r+2,r-1]==0 and b[r]==0 and b[r+1]!=0 and b[-1]!=0
    assert all(A[i,j]==0 for i in range(p)for j in range(i,p))
    print(f'p={p}: highest cross entry zero, required weights nonzero; a={a}.')
    return A,b,a,d
def h1(A,b):
    p=A.rows
    A=[[F(A[i,j])for j in range(p)]for i in range(p)]
    b=list(map(F,list(b)))
    P=[[F(0)]*p for _ in range(p)];Q=[[F(0)]*p for _ in range(p)]
    for i in range(p):P[i][0]=F(1);Q[i][0]=b[i]
    for k in range(1,p):
        for i in range(p):
            P[i][k]=sum((A[i][j]*P[j][k-1]for j in range(i)),F(0))
            Q[i][k]=sum((A[j][i]*Q[j][k-1]for j in range(i+1,p)),F(0))
    H=max(F(1),*(abs(b[i]*c)for i in range(p)for c in P[i]))
    for i in range(p):
        for j in range(i):
            for k in range(p-1):
                H=max(H,abs(A[i][j]*sum((Q[i][s]*P[j][k-s]for s in range(k+1)),F(0))))
    return H
for p in range(6,21,2):
    A,b,a,d=construct_even(p)
    if p==6:
        for den in (100,1000,10000):
            h=S.Rational(1,den)
            E,v=ext.physical(A,b,[[0,h],[a],[d],[1,1+h]])
            count,delta,M=ext.raw_res(E,v)
            H=h1(E,v)
            print(f'  h=1/{den}: {count} raw weights; delta/h={float(delta/F(h)):.9g}, H1*h={float(H*F(h)):.9g} (exact arithmetic).')

# Fixed arbitrary stability polynomial counterexample.
h,z,r1,r2,r3,r4,k=S.symbols('h z r1 r2 r3 r4 k',nonzero=True)
A=S.zeros(5);A[1,0]=h;A[2,0]=r4-k/h;A[2,1]=k/h;A[3,2]=A[4,2]=1;A[4,3]=h
b3=(r3-1)/k;b2=(r2-r4*b3-1)/h;b1=r1-b2-b3
b=S.Matrix([[b1,b2,b3,-1/h,1/h]])
inv=sum((z**j*A**j for j in range(5)),S.zeros(5))
P=inv*S.ones(5,1);Q=b*inv
assert S.expand(1+z*(b*P)[0]-(1+r1*z+r2*z**2+r3*z**3+r4*z**4+k*z**5))==0
assert S.expand(Q[2]-(b3+z*z))==0
for i in range(5):
    assert S.denom(S.cancel(h*b[i]*P[i])).has(h)==False
    for j in range(i):assert S.denom(S.cancel(h*A[i,j]*Q[i]*P[j])).has(h)==False
assert S.cancel(b[3]*A[3,2]*A[2,1]+k/h**2)==0
print('Fixed arbitrary degree-five polynomial: first derivative poles <=1, a mixed pole exactly2.')

# General unequal endpoint blocks: symbolic integral and exact odd solves.
h0,N,A0=S.symbols('h0 N A0')
p0=h0+N+2; s0=p0-1
mom={(0,0):1,(1,0):(h0+1)/s0,(0,1):h0/s0,
     (2,0):(h0+1)*(h0+2)/(s0*p0),(1,1):h0*(h0+2)/(s0*p0),
     (0,2):h0*(h0+1)/(s0*p0)}
# L was constructed using the original symbols a,d; retain them explicitly.
aa,dd,XX,YY=S.symbols('aa dd XX YY')
LL=aa*dd*(XX-aa)*(XX-dd)-dd*(1-aa)*XX*YY+(1-aa)*(1-dd)*YY**2+(1-aa)*(dd**2-aa+aa*dd)*YY
EL=sum(c*mom[k]for k,c in S.Poly(LL,XX,YY).terms())
assert S.cancel(EL.subs(dd,(h0+1)/p0)-(aa-1)*(aa*(N*h0*(p0+1)-1)-N*h0*(h0+1))/(s0*p0**2))==0
beta=(h0+1)*(h0+2)/(s0*p0)-(aa+(h0+1)/p0)*(h0+1)/s0+aa*(h0+1)/p0
assert S.cancel(beta-(h0+1)*(1-aa)/(s0*p0))==0
print('Unequal blocks: exact normalized quadratic integral and tail guard verified.')
for p in range(7,20,2):
    r=(p-1)//2;N=p-r-2;s=N+1
    a=S.Rational(N*r*(r+1),N*r*(p+1)-1);d=S.Rational(r+1,p)
    A,b,C,e=ext.tail_one_split(r,s,a,d)
    T=S.eye(p);o=r+1
    for i in range(s):
        for j in range(s):T[o+i,o+j]=0
    T[o,o]=1
    for j in range(s-1):
        if j==0:T[o+j+1,o]=1
        else:T[o+j+1,o+j]=1
        T[o+j+1,o+j+1]=1-d
    A,b=T*A*T.inv(),b*T.inv()
    assert A[r+2,r-1]==0 and b[r]==0 and b[r+1]!=0 and b[-1]!=0
    print(f'p={p}: unequal blocks {r},{N}; highest cross zero, required weights nonzero; a={a}, d={d}.')
