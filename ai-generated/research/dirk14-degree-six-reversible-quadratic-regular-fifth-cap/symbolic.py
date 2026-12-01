"""Exact rational-function identity for the regular causal fifth determinant."""
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

K,a,b,f=field("a b f",QQ)
R,x=ring("x",K)
one=K.one
J=lambda p:R.from_dict({(i+1,):c/(i+1) for (i,),c in p.items()})


def inv(v,w):
    mm,m=w,v
    r,s=R.zero,R.one
    while m:
        z,t=mm.div(m)
        mm,m=m,t
        r,s=s,r-z*s
    assert mm.degree()==0
    return r.quo_ground(mm[(0,)])


def at(p,t):
    t=K(t)
    ans=K.zero
    for i in range(p.degree(),-1,-1):
        ans=ans*t+p.get((i,),K.zero)
    return ans


V=R(a)+b*x+x*x
F=1+f*x
k=f+one/3
W=(J(V)+F*V).quo_ground(k)
U=(-J(W)*inv(V,W)).rem(W)
R0,rem=(J(W)+U*V).div(W)
assert not rem
E=F*R0-k*U
Dd=16*a-3*b*b
Ed=8*a-b*b
w=-2*a*b/Ed
assert E==(f-1)*Ed/(4*Dd)*x*(x-w)
Fden=2*a*b*f-Ed
assert at(F,w)==-Fden/Ed
theta=-k/at(F,w)
V4=V+theta*W
W4=(x-w)*W
assert at(V4,w)==-4*a*a*b*(6*a-b*b)*Dd/(3*Ed**2*Fden)
A1=-J(J(V4))
A2=-J(J((x-w)*V))
iv=inv(V4,W4)
B1=(-A1*iv).rem(W4)
B2=(-A2*iv).rem(W4)
D,rem=(A1*B2-A2*B1).div(x*x*W4)
assert not rem
lead=-Ed**3*(3*f+1)/(240*(6*a-b*b)*Dd*Fden)
assert D==lead*(x-w)**2
assert at(B1,0)==-a*a*b*b*(44*a*f+8*a-8*b*b*f-b*b)/(10*(6*a-b*b)*Dd*Fden)
assert at(B2,0)==-2*a*a*b*b*(11*a-2*b*b)/(5*(6*a-b*b)*Ed*Dd)
assert 44*a*f+8*a-8*b*b*f-b*b-5*b*b/11==(4*f+8*one/11)*(11*a-2*b*b)
print("Exact normalized third/fourth quotients, all repeated-root factors, and the distinct original zero-clock mark obstruction.")
