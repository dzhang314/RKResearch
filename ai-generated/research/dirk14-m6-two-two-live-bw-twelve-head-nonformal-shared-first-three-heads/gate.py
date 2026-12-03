#!/usr/bin/env python3
"""Check the undivided normalized primitive and actual fifth-head transfer."""
import sys
from fractions import Fraction as F
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
if direct:
    from direct_poly import var,equiv
    s,x,y,r=map(var,range(4))
else:
    import sympy as S
    s,x,y,r=S.symbols("s x y r")
    def equiv(a,b,modquad=False):
        p=S.together(a-b).as_numer_denom()[0]
        return (not S.rem(p,x*x-3*x+1,x) if modquad else S.expand(p)==0)

def m3_tap(z,p,q,m):
    return (m[2]-(p+q)*m[1]+p*q*m[0])/(z*(z-p)*(z-q))
def m2_tap(z,p,m):
    return (m[1]-p*m[0])/(z*(z-p))

H=s**3/6
B=3*(1-s)*(1-2*s)/s**2
U=s**2/(36*(1-s))
rx=x**3*(x-2)/(1-2*x)
tx=U*rx/H
A43=m2_tap(1,x,[x**2/2-s*tx,x**3/3-s*s*tx])
A44=m2_tap(x,1,[x**2/2-s*tx,x**3/3-s*s*tx])
ell1=(2-3*s)/(6*(1-s))
ellx=A43/rx+A44
assert equiv(x**3*(x-2)/12,tx*s*(1-s)*(F(1,2)-x))
assert equiv(s*(s-1)*(s-x)-B*H,s*(s-1)*(F(1,2)-x))
print("Raw4 B4 pivot and the two impossible pre-fourth return aggregates are exact.")
M1=(4-5*s-5*s**2)/(30*U)
Mx=(x**3*(4*x**2-5*x-5)/30+tx*s*(s-1)*(s-x)*(s+1+x))/(U*rx)
def ell(z): return ell1+(z-1)*(ellx-ell1)/(x-1)
def M(z): return M1+(z-1)*(Mx-M1)/(x-1)

Q=(x*x-4*x+1)*y+x*x+x
J=(4*x*x-13*x+4)*y+x*x+x
N=-3*y*y+5*(x+1)*y-10*x
p=y**3*(x-2)*N
k=y**3*(-N)/60
m5=k+U*r*((1+x+y)*B+s*(s-1)*(s-x)*(s-y)/H-M(y))
assert equiv(m5,-(J*r+p)/(60*(x-2)))
print("True B5 comparison is the undivided J*r+y^3(x-2)*N, including J=0.")

def av_res(y,r):
    v=U*r
    inp=[y**2/2-v*s/H,y**3/3-v*s*s/H,y**4/4+v*(B-s**3/H)]
    return m3_tap(1,x,y,inp)+rx*m3_tap(x,1,y,inp)+r*m3_tap(y,1,x,inp)-ell(y)*r
assert equiv(av_res(y,-p/J),3*y**3*(x-y)*(y-1)*Q**2/((2*x-1)*J**2))
gden=12*(11*x-4)
assert equiv(av_res(x+1,r),-(5*x-2)*(r-5*(x-1))**2/gden,True)
JA=4*x*x-13*x+4; JB=x*x+x
resultant=-3*JB**2-5*(x+1)*JB*JA-10*x*JA**2
assert equiv(resultant,-18*x*(2*x-5)*(5*x-2)*(x*x-3*x+1))
def exact_y(X):
    return -X*(X+1)/(4*X*X-13*X+4)
assert exact_y(F(5,2))==F(5,2) and exact_y(F(2,5))==1
assert equiv(-JB/JA,x+1,True)
assert equiv((x*x-4*x+1)*(x+1)+x*x+x,0,True)
q=x*x-4*x+1
Y=-x*(x+1)/q
Jh=JA*Y+JB
Nh=-3*Y**2+5*(x+1)*Y-10*x
ratio=x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)/q**4
assert equiv(-Y**3*(x-2)*Nh/Jh,ratio)
assert equiv(ratio,5*(x-1),True)
print("Exact true Av square and divided or singular ratio check: the golden two embeddings retain r=5(x-1).")

b1=-s; b2=-s*s; b3=B*H-s**3
R=s**4+(1+x+y)*b3-(x+y+x*y)*b2+x*y*b1-H*M(s)
G=5*(x-2)*(2*x-1)*y-6*s*(x-1)**2+x*x+x
assert equiv(R,s*(s-1)*G/(10*(x-2)))
Theta=-x*(x+1)*(3*x*x-7*x+3)/(2*(x-1)**2*q)
assert equiv(5*(x-2)*(2*x-1)*Y-6*Theta*(x-1)**2+x*x+x,0)
assert equiv(Theta-Y,-x*(x+1)*(x*x-3*x+1)/(2*(x-1)**2*q))
print("Actual raw6 return B5 condition, and its forbidden same-clock equality on the golden fibre.")
