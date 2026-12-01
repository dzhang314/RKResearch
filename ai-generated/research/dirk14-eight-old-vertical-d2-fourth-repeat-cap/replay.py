"""Exact genuine fourth nonflat continuation gate."""
from math import prod
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

K,r,w=field("r w",QQ)
Z,O=K.zero,K.one
P,t=ring("t",K)


def evaluate(p,u):
    return sum((a*(u**i if i else O)for (i,),a in p.items()),Z)


def primitive(p):
    return sum((a*t**(i+1)/(i+1)for (i,),a in p.items()),P.zero)


def ip(xs,ys):
    return sum((q*prod((t-v)/(u-v)for v in xs if v!=u)for u,q in zip(xs,ys)),P.zero)


c=1/(1-w+w*w/5)
a=c*w*w/5
H=c*t*(t*t-w*t+w*w/5)/6
JH=primitive(H)
h= evaluate(H,r)
g=(-evaluate(JH,r)/h+6*evaluate(JH,O))/(r-1)
f=-6*evaluate(JH,O)-g
F=f+g*t
k=c*(g+O/4)/6
z=-a*f/(6*k*r)
sites=[O,r,z]
heights=[O/6,h,evaluate(H,z)]
C=t*(t-1)*(t-r)*(t-z)
assert JH+H*F==k*C
JC=primitive(C)
Q=ip(sites,[-evaluate(JC,u)/v for u,v in zip(sites,heights)])
R=H.get((1,),Z)*Q.get((0,),Z)/C.get((1,),Z)+(O/5+H.get((3,),Z)*Q.get((2,),Z))*t
assert JC+H*Q==C*R
assert evaluate(F,w)==evaluate(R,w)
assert not evaluate(F*R-k*Q,w)
theta=-k/evaluate(F,w)
L=H+theta*C
P5=(t-w)*C
JP=primitive(P5)
assert not evaluate(JP,w)
print("The actual regular fourth has the balanced repeated contact.",flush=True)

sites.append(w)
heights.append(evaluate(L,w))
Om=(t-w)*H
Jom=primitive(Om)
A=primitive(Jom)
assert A==c*t**3*(t-w)**3/180
assert not evaluate(Jom,w) and not evaluate(primitive(t*Om),w)
U=ip(sites[:3],[-evaluate(Jom,u)/v for u,v in zip(sites[:3],heights[:3])])
assert not evaluate(Jom+L*U,w)
B=ip(sites,[evaluate(A,u)/v for u,v in zip(sites,heights)])
Q5=ip(sites,[-evaluate(JP,u)/v for u,v in zip(sites,heights)])
assert evaluate(B,Z)==-12*r*z*k/c
print("Exact true waiting conditions prevent any nonflat group other than the fourth.",flush=True)

s0=theta*P5-(t-w)*L
p0=P5*Jom+s0*JP
p1=P5*U+s0*Q5+(t-w)*JP
p2=(t-w)*Q5
det=p0*B*B+p1*A*B+p2*A*A
assert det==k*t**4*(t-1)**2*(t-r)**2*(t-z)**2*(t-w)**6/30
print("Independent true quadratic and linear difference have only collision roots, without height-pivot division.",flush=True)
