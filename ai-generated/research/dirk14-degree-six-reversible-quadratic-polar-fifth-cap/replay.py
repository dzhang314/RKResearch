"""Exact proper-first-three polar fourth and fifth, with no slope division."""
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

K,a,b=field("a b",QQ)
R,x=ring("x",K)
I=K.one
J=lambda p:R.from_dict({(i+1,):c/(i+1) for (i,),c in p.items()})


def inv(v,w):
    p,q=w,v
    d,e=R.zero,R.one
    while q:
        z,r=p.div(q)
        p,q=q,r
        d,e=e,d-z*e
    assert p.degree()==0
    return d.quo_ground(p[0,])


def at(p,t):
    t=K(t)
    z=K.zero
    for i in range(p.degree(),-1,-1):
        z=z*t+p.get((i,),K.zero)
    return z


V=R(a)+b*x+x*x
F=1+x
k=4*I/3
W=(J(V)+F*V).quo_ground(k)
b0=-J(J(V))
Bs=(-b0*inv(V,W)).rem(W)
M,rem=(b0+V*Bs).div(W)
assert not rem
D,C=16*a-3*b*b,8*a-b*b
assert F*M-k*Bs==x*(C*x+2*a*b)/(3*D)
print("The actual original second mark, without slope division, forces X*((8a-b^2)*X+2ab)/(3*(16a-3b^2)).")

w=-2*a*b/C
Fd=2*a*b-C
assert at(F,w)==-Fd/C
theta=-k/at(F,w)
V4=V+theta*W
W4=(x-w)*W
assert at(V4,w)==-4*a*a*b*(6*a-b*b)*D/(3*C**2*Fd)
A1=-J(J(V4))
A2=-J(J((x-w)*V))
iv=inv(V4,W4)
B1=(-A1*iv).rem(W4)
B2=(-A2*iv).rem(W4)
coeff=-C**3/(60*(6*a-b*b)*D*Fd)
assert A1*B2-A2*B1==coeff*x*x*W4*(x-w)**2
assert at(B1,0)==-a*a*b*b*(52*a-9*b*b)/(10*(6*a-b*b)*D*Fd)
assert at(B2,0)==-2*a*a*b*b*(11*a-2*b*b)/(5*(6*a-b*b)*C*D)
assert 52*a-9*b*b-5*b*b/11==52*I/11*(11*a-2*b*b)
print("Exact f=1 fifth square and incompatible live-height original zero equations.")
