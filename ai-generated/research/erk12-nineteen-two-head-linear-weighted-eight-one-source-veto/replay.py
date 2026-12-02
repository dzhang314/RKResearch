"""Elementary exact arithmetic of the weighted one-source veto."""

import sympy as s

y,t,p,q,x,f=s.symbols("y t P Q X f")
L=lambda z:(z-1)*(z-t)
kap=lambda z:p*L(z)/L(p)


def zero(z):
    assert s.cancel(z)==0


zero(q*(t-q)-kap(q)*(t-p)-(q-t)*(q-p)/(p-1))
zero(kap(0)-p*t/L(p))
v=[1,t,p,q]
A=s.Matrix([[z**j for z in v] for j in range(1,5)])
prod=s.prod(v)*s.prod(v[j]-v[i] for j in range(4) for i in range(j))
zero(A.det()-prod)
A0=s.Matrix([[z**j for z in [1,p,q]] for j in range(1,4)])
zero(A0.det()-p*q*(p-1)*(q-1)*(q-p))

D=lambda h:h+y*s.diff(h,y)
h=y*(y-1)*(y-p)
zero(D(y*h).subs(y,1)-D(h).subs(y,1))
zero(f*(D(y*h)-D(h)).subs(y,p)-f*p*(p-1)*s.diff(h,y).subs(y,p))
zero(s.diff(h,y).subs(y,p)-p*(p-1))
print("constant coefficient, exact Vandermonde factors and rank-zero derivative test",flush=True)
