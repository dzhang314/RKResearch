"""Exact ninth compatibility after a genuinely independent polar repeat."""
from sympy import Rational as Q,symbols,integrate,cancel,factor,Poly,discriminant
v,t,s=symbols("v t s")
I=lambda p:integrate(p.subs(v,t),(t,0,v))
H=v*(1-5*v+5*v*v)
F=Q(1,8)+(v-1)/3
R=Q(1,8)+(v-1)/5
k=Q(35,12)
C=v*(2*v-1)*(7*v*v-7*v+1)/14
q=(F*R-v*(v-1)/15)/k
assert cancel(I(H)+H*F-k*C)==0
assert cancel(I(C)+H*q-C*R)==0
B=Q(3,2)*(F*F-k*q)
K1=(q*(F-R)+q.diff(v)*B)*Q(5,6)
theta=-k/F.subs(v,1)
hs=H+theta*C
cs=C*(v-1)
fs=F+theta*q
bs=B+theta*K1
qs=(v-1)*q+K1
g=(v-1)*(I(hs)+s*fs+(s-hs)*(I(cs)+s*qs)/cs)-I(I(hs))+s*bs
g0=s*s+2*v*(56*v**4-112*v**3+73*v*v-17*v+1)*s
g0+=4*v**4*(v-1)**2*(7*v*v-7*v+2)
scale=(v-1)/(12*v*(2*v-1)*(7*v*v-7*v+1))
assert cancel(g-scale*g0)==0
d=4*v*v*(2*v-1)**2*(7*v*v-7*v+1)**2*(16*v*v-16*v+1)
assert cancel(discriminant(Poly(g0,s),s)-d)==0
print("Exact actual ninth mark-difference quadratic after elimination of the independent repeated tap.")
