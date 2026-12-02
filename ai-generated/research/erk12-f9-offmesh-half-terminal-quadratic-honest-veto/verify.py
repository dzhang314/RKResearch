"""Exact symbolic ingress, zero-fifth dispatch and signed leading propagation."""
import sympy as S
from fractions import Fraction as F

s,w,u=S.symbols('s w u')
t=s*w
eta=4*s/3-2
fs=-s**2/4
ft=-t*t*(3*s-2*t)/(4*s)
pt=t*t*(t-s)/s**2
gs=s*s-2
gt=-2+(pt*s**3-t**4/4)/ft
g0=gs-(gt-gs)*s/(t-s)
h=s/(3*s-2*t)
A,B=2*u,(eta+2)*u
q=(B-A*s)/(t*(t-s));p=(A-q*t)/s
assert S.factor(p*s+q*t-A)==S.factor(p*s*s+q*t*t-B)==0
assert S.factor((-2*u+p*s**3+q*t**3)/u-g0+s*s*w*(4*w-5)/(3*(2*w-3)))==0
assert S.factor((p*fs+q*ft)/u+h*s+s*w*(2*w-1)/(3*(2*w-3)))==0
print('Actual live third-zero two-tap quartic residuals: distinct required factors')

alpha,beta,b0,v,q0,q1=S.symbols('alpha beta b0 v q0 q1')
def at(J):
    b=[b0]+[int(j==J) for j in range(1,5)]
    m=lambda j:(j+1)*(alpha*b[j-1]+beta*b[j])
    rem=[S.expand(m(j+1)-v*m(j)-q0*b[j]-q1*b[j+1])for j in range(1,4)]
    return m(2),rem
m,r=at(1)
assert r==[-2*alpha*b0*v+3*alpha-2*beta*v-q0,-3*alpha*v,0] and m==3*alpha
m,r=at(2)
assert r==[-2*alpha*b0*v+3*beta-q1,4*alpha-3*beta*v-q0,-4*alpha*v]
assert S.factor(r[1].subs({alpha:0,beta:q1/3}))==-q0-q1*v
m,r=at(3)
assert r==[-2*alpha*b0*v,4*beta-q1,5*alpha-4*beta*v-q0] and m==0
m,r=at(4)
assert r==[-2*alpha*b0*v,0,5*beta-q1] and m==0
print('All four original zero-fifth transfers and exceptional honest reads: exact')

from math import prod
def den(T,i):
    return prod(T[i]-t for j,t in enumerate(T)if j!=i)
def lead(T,V):
    return sum(x/den(T,i)for i,x in enumerate(V))
def weighted(T,g,j):
    return lead(T,[a*t**(j+1)for a,t in zip(g,T,strict=True)])
p=[F(-5,3),F(3,5),F(7,4),F(-1,9),F(16,7),F(1,11),F(-7,6),F(3,7)]
c=F(-13,7)
for z in range(9):
    xs=p[:z]+[F(0)]+p[z:]
    for ds,rs in ((0,0),(1,0),(1,1),(2,0)):
        Q=lambda x:2*x-F(15,19)
        R=lambda x:1 if rs==0 else x-F(40,3)
        g=[c*Q(x)*R(x)/x**ds if x else F(8,17)for x in xs]
        assert all(g)
        for n in range(6,10):
            T=xs[:n]
            q=2 if n==6 else ds+1
            assert all(Q(x)*R(x)*x/a==x**(ds+1)/c for a,x in zip(g[:n-1],T[:-1],strict=True))
            want=weighted(T,g[:n],q)
            assert want==0
            ga=g[:n]
            ga[-1]+=F(17,9)
            w=ga[-1]*T[-1]**ds-c*Q(T[-1])*R(T[-1])
            assert weighted(T,ga,q)==w*T[-1]**(q+1-ds)/den(T,n-1)
print('Signed rational propagation identity on all nine physical zero placements and four ratio types')

# Independent four-site moment reconstructions used when the fifth is zero.
T=p[:4]
R=lambda x:F(3,2)-x
P=prod(-x for x in T)
for J in (1,3,4):
    if J==1:g=[-P*R(x)/x**2 for x in T]
    elif J==3:g=[R(x)*(x-sum(T))/x for x in T]
    else:g=[R(x)/x for x in T]
    vals=[lead(T,[a*x**(j+1)/R(x)for a,x in zip(g,T,strict=True)])for j in range(4)]
    assert vals==[int(j==J-1)for j in range(4)]
    if J==3:
        assert lead(T,[a/R(x)for a,x in zip(g,T,strict=True)])==sum(T)/P
print('Independent exact point-evaluation and leading cases for the four nonzero predecessors')
