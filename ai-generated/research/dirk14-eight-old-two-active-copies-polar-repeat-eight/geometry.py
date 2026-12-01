"""Exact shape of a separated polar fourth and a fifth-occurrence repeat."""
from sympy import Rational as Q, symbols, integrate, cancel, factor
v,t,h,p=symbols("v t h p",nonzero=True)
J=lambda a:integrate(a.subs(v,t),(t,0,v))
r,f=Q(1,5),Q(1,3)
for n,hn,prev in [(2,1,0),(3,-5,1),(4,5,-5)]:
    assert (f*r+(r-f)/n)*hn+(Q(1,n)-r)*(f+Q(1,n-1))*prev==0
F=p+f*(v-1)
R=p+r*(v-1)
H=h*v*(1-5*v+5*v*v)
k=35*h/12
C=cancel((J(H)+H*F)/k)
q=cancel((F*R-f*r*v*(v-1))/k)
assert cancel(J(C)+H*q-C*R)==0
assert cancel(J((v-1)*C).subs(v,1))==0
B=(F*F-k*q)/(1-f)
K1=(q*(F-R)+q.diff(v)*B)/(1+r)
assert cancel(K1.subs(v,1))==0
assert cancel(C.subs(p,Q(1,8))-v*(2*v-1)*(7*v*v-7*v+1)/14)==0
s=H.subs(v,1)-k*C.subs(v,1)/F.subs(v,1)
assert cancel(s.subs(p,Q(1,8))+2*h/3)==0
print("Exact separated polar geometry and free repeated height at the literal previous label.")
