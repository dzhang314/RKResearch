#!/usr/bin/env python3
"""Exact audit of five-stage universal quadratic-rate identities."""
from fractions import Fraction as F
from random import Random
from math import prod
import sympy as S

R=S.Rational

# Independently check all sixteen nonconstant low-grade moments used.
leaf=()
def ext(t):return (t,)
def power(t,k):return t*k
def rootsum(t,s):return t+s
def order(t):return 1+sum(map(order,t))
def fac(t):return order(t)*prod(map(fac,t))
c=ext(leaf);d=ext(c)
trees=[
    (c,2),(power(c,2),3),(power(c,3),4),(power(c,4),5),
    (d,6),(rootsum(c,d),8),(rootsum(power(c,2),d),10),(power(d,2),20),
    (ext(power(c,2)),12),(ext(power(c,3)),20),(ext(d),24),(ext(rootsum(c,d)),40),
    (ext(ext(power(c,2))),60),(ext(ext(d)),120),(rootsum(c,ext(power(c,2))),15),
    (rootsum(c,ext(d)),30)]
assert all(fac(t)==n and order(t)<=5 for t,n in trees)
assert len({t for t,n in trees})==16
print('All 16 nonconstant rooted-tree factorials pass.')

# Explicit coefficient/error bounds in README, all with x=|u|>=0.
x=S.symbols('x',nonnegative=True)
def nonneg(poly):
    assert all(a>=0 for a in S.Poly(S.expand(poly),x).all_coeffs())
Aerr=20*(1+x);Abound=15*(1+x);Uerr=40*(1+x)
nonneg(Aerr-240*(R(1,60)+x/24+(2+5*x)/120))
nonneg(Abound-(2+5*x+Aerr/2))
nonneg(Uerr-(2+4*x+Aerr+Abound))
nonneg(7*(1+x)-(R(1,3)+x/2+(Aerr+Abound)/6))
nonneg(5*(1+x)-(R(1,4)+x/3+(Aerr+Abound)/8))
nonneg(40*(1+x)-24*(R(1,6)+x/3+Abound/12))
nonneg(32*(1+x)-24*(R(1,15)+x/8+(Aerr+Abound)/30))
assert 2*(80+144)==448
print('Every explicit error-envelope coefficient passes.')

u,v,k,w,p,q,B,U,W=S.symbols('u v k w p q B U W')
f=lambda x:x*(x-u)*(x-v)
j=q-w*p;jp=k*p-q
N=S.expand(jp**2*f(w)-j**2*f(k))
H=S.cancel(N/(k-w))
assert S.Poly(H,u,v,k,w,p,q).as_expr()==H
assert S.degree(H,v)<=1
assert S.expand((k-w)*H-N)==0
# Two-point square moment identity, derive from generic b4,b5,P4,P5
b4,b5,J,K=S.symbols('b4 b5 J K')
p0=b4*J+b5*K;q0=b4*k*J+b5*w*K;m=b4*J**2+b5*K**2
T=b4*f(k)+b5*f(w);U0=24*B*J
j0=q0-w*p0;S0=(k-w)*T-b4*(k-w)*f(k)
H0=H.subs({p:p0,q:q0},simultaneous=True)
assert S.expand(U0*j0*T/24-B*(m*S0-H0))==0
print('Exact two-point square moment polynomial quotient and identity pass.')

# Independent symbolic support calculations in a genuinely general tableau.
A=S.zeros(5);aij={(i,j):S.symbols(f'a{i+1}{j+1}') for i in range(5)for j in range(i)}
for (i,j),x0 in aij.items():A[i,j]=x0
b=S.Matrix(1,5,S.symbols('b1:6'));c0=A*S.ones(5,1);C=S.diag(*c0)
d0=A*c0;u0,v0,k0,w0=list(c0)[1:];D,E=d0[2],d0[3]
B0=b[4]*A[4,3];z=A[3,2];chi=(b*A**2*d0)[0];mu=(b*A*d0)[0]
scalar=lambda X:X[0]
sq=lambda X:X.applyfunc(lambda y:y*y)
cube=lambda X:X.applyfunc(lambda y:y**3)
e5=S.Matrix([0,0,0,0,1])
expand=S.expand
assert expand(chi-B0*z*D)==0
# Check cross-multiplied definition of a and P, easier than rational expansion.
num=(b*A**2*sq(c0))[0]-u0*mu
assert expand(num-B0*z*v0*(v0-u0))==0
P=chi*(sq(c0)-u0*c0)-num*d0   # chi times P in proof
assert all(expand(P[i])==0 for i in range(3))
assert all(expand(x0)==0 for x0 in A*P-A[4,3]*P[3]*e5)
U0=24*(b*A*P)[0]
assert expand(B0*P[3]-U0/24)==0
g=b*A*(S.eye(5)-C)-2*b*A**2
assert expand(g[4])==0 and expand(g[3]-B0*(1-k0))==0
assert expand((g*P)[0]-(1-k0)*U0/24)==0
assert expand((b*C*A*P)[0]-w0*U0/24)==0
# Direct support proof for the cubic abscissa moment.
t0=(b*A*cube(c0))[0]-(u0+v0)*(b*A*sq(c0))[0]+u0*v0*(b*d0)[0]
assert expand(t0-B0*k0*(k0-u0)*(k0-v0))==0
assert expand((b*A*C*d0)[0]-v0*mu-B0*E*(k0-v0))==0
assert expand((b*C*A*d0)[0]-w0*mu-(k0-w0)*b[3]*z*D)==0
print('All exact support identities in a symbolic arbitrary 5-stage tableau pass.')

# Exact rational replays, including repeated/zero abscissae and signed weights.
rng=Random(23017);checked=0;degenerate=0
for case in range(36):
    if case<6:
        clocks=[
            [0,1,1,2,3], # u=v
            [0,1,2,2,3], # v=k
            [0,1,2,3,2], # v=w
            [0,1,2,3,1], # u=w
            [0,1,0,3,0], # f(w)=0, v=0
            [0,1,2,0,3], # k=0
        ][case]
    else:
        clocks=[0,rng.choice([-2,-1,1,2])]+[rng.randint(-5,5) for _ in range(3)]
    A1=[[F(0) for _ in range(5)] for _ in range(5)]
    for i in range(1,5):
        for j0 in range(1,i):
            A1[i][j0]=F(rng.choice([-3,-2,-1,1,2,3]),rng.randint(1,4))
        A1[i][0]=F(clocks[i])-sum(A1[i][1:i])
    b1=[F(rng.choice([-3,-2,-1,1,2,3]),rng.randint(1,4))for _ in range(5)]
    mv=lambda x:[sum(a*b for a,b in zip(row,x))for row in A1]
    weight=lambda x:sum(a*b for a,b in zip(b1,x))
    entry=lambda x,y:[a*b for a,b in zip(x,y)]
    c1=mv([F(1)]*5);d1=mv(c1);u1,v1,k1,w1=c1[1:]
    chi1=weight(mv(mv(d1)));mu1=weight(mv(d1));B1=b1[4]*A1[4][3]
    assert chi1 and B1 and b1[4]
    a1=(weight(mv(mv(entry(c1,c1))))-u1*mu1)/chi1
    PP=[x*x-u1*x-a1*y for x,y in zip(c1,d1)]
    assert PP[:3]==[0,0,0]
    UU=24*weight(mv(PP));p1=weight(PP);q1=weight(entry(c1,PP));m1=weight(entry(PP,PP))
    assert B1*PP[3]==UU/24
    if not UU or k1==w1:
        continue
    f1=lambda x:x*(x-u1)*(x-v1)
    W1=k1-w1;T1=weight(list(map(f1,c1)));j1=q1-w1*p1
    S1=W1*T1-24*B1*j1*f1(k1)/UU
    H1=((k1*p1-q1)**2*f1(w1)-j1*j1*f1(k1))/W1
    assert UU*j1*T1/24==B1*(m1*S1-H1)
    checked+=1
    if len(set(c1))<5:degenerate+=1
print(f'{checked} exact rational square moment replays, including {degenerate} repeated/zero-clock tableaux, pass.')

# Every nonzero limit constant in the proof.
assert R(1,4)**2!=R(1,3)*R(1,5)
assert R(1,120)*R(3,5)/R(9,50)==R(1,36)
assert R(1,120)/(R(1,2)*R(1,20))==R(1,3)
assert (R(1,4)-(R(2,5)+1)/3+R(2,5)/2)==-R(1,60)
assert -R(1,3)+R(1,2)/2==-R(1,12)
assert R(1,30)-R(1,24)==-R(1,120)
print('All nonzero limiting obstruction constants pass.')
