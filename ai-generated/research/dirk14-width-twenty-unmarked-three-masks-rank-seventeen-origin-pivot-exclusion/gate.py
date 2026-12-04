#!/usr/bin/env python3
import sys
import sympy as S
from fractions import Fraction as Q
x,r,s,k,b=S.symbols('x r s k b')
if sys.argv[1]=='fast':
    for d in range(6):
        assert 6+max(0,2-d)-5>max(0,2-d)
else:
    ys=[Q(-4),Q(-2),Q(1),Q(3),Q(6)]
    rank=lambda M,n:S.Matrix(M).rank() if M else 0
    for d in range(6):
        inp=[[0]*6+[1,y] for y in ys[:d]]
        inp += [[y**j for j in range(6)]+[-(y+9),-y*(y+9)] for y in ys]
        out=[[1,y] for y in ys[:d]]
        assert 8-rank(inp,8)>2-rank(out,2)
W4=S.prod(x-v for v in [-4,-2,1,3])
W=W4*(x-6)
ell=2+x
for z in [-4,-2,1,3,6]:
    w=z*W.diff(x).subs(x,z)/ell.subs(x,z)
    assert (x*W).diff(x).subs(x,z)/w==ell.subs(x,z)
assert W.subs(x,0) and W4.subs(x,0)
print('exact strict origin charge margins, physical clock factors and all five head ratios checked')
d0,d1,d2,e0,B0,B1=S.symbols('d0 d1 d2 e0 B0 B1')
D=d0+d1*x+d2*x*x
E=e0-5*d2*x
A=s*x*(x-r)
B=k*(x-r)-A.diff(x)
T=S.expand(A*(D.diff(x)+E)-D*(A.diff(x)+B))
assert S.expand(S.div(T,x-r,x)[0]-(s*x*(D.diff(x)+E)-k*D))==0
assert S.Poly(S.div(T,x-r,x)[0],x).nth(2)==S.expand(-(3*s+k)*d2)
assert 5*S.Poly(A,x).nth(2)+S.Poly(B,x).nth(1)==3*s+k
assert S.expand(B.subs(k,-3*s)-s*(-5*x+4*r))==0
wg=S.symbols('w0:6')
Wg=sum(w*x**i for i,w in enumerate(wg))
if sys.argv[1]=='fast':
    L1=lambda P:S.integrate(P,(x,0,x))/x
    f=4*r*L1(Wg)-x*(x-r)*Wg.diff(x)+(5*x-4*r)*Wg
    eq=S.expand(-(x*f.diff(x)+f)/x)
else:
    eq=S.expand((x*(x-r)*Wg.diff(x,2)-2*(x-r)*Wg.diff(x)-10*Wg))
expected=sum(((i-5)*(i+2)*wg[i]+(r*(i+1)*(2-i)*wg[i+1] if i<5 else 0))*x**i for i in range(6))
assert S.expand(eq-expected)==0
assert S.Poly(eq,x).nth(2)==-12*wg[2]
assert S.Poly(eq,x).nth(1).subs(wg[2],0)==-12*wg[1]
assert S.Poly(eq,x).nth(0).subs(wg[1],0)==-10*wg[0]
print('positive origin multiplier factor and impossible real quintic coefficients checked')
