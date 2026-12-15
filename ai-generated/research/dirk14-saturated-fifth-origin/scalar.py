#!/usr/bin/env python3
"""Exact characteristic-zero scalar identities for the genuine pure endpoint cut."""
import sympy as s

b,z=s.symbols('b z')
D=b*b-4*b+1
I=b*b-3*b+1
P=5*b*b-14*b+5
h6=2*b**6-10*b**5+21*b**4-30*b**3+21*b**2-10*b+2
guard=b*(b+1)*(b-1)*(b-2)*(2*b-1)*D*I*P
K=s.QQ.frac_field(b)
poly=lambda p:s.Poly(p,z,domain=K)
J=lambda p:p.integrate()
P3=poly(z*(z-1)*(z-b))
F=J(P3)
c=-b*(b+1)/D
m=6*(b-1)**2/(5*(1-2*b)*(2-b))
t=-b*(b+1)*(3*b*b-7*b+3)/(2*(b-1)**2*D)
d=2*t-c
P4=poly(z-c)*P3
P5=poly(z)*P4
L=poly(m*(z-t))
old3=(1,b,c)
old4=(*old3,d)
def val(p,x):return s.cancel(p.eval(x))
def fit(xs,ys):
    ans=poly(0)
    for i,(x,v) in enumerate(zip(xs,ys)):
        nodal=poly(s.prod(z-y for j,y in enumerate(xs) if j!=i))
        ans+=nodal.mul_ground(s.cancel(v/nodal.eval(x)))
    return ans
def clear_guard(f,g):
    p=s.Poly(f,b)
    gg=s.Poly(g,b)
    while p.degree()>0:
        h=s.gcd(p,gg)
        if h.degree()==0:break
        p=p.exquo(h)
    return p
num=lambda x:s.fraction(s.cancel(x))[0]

for r in old3:
    assert s.cancel(val(J(P4),r)-val(L,r)*val(F,r))==0
assert s.cancel(val(J(P4),t)/(t*t*(t-1)*(t-b)*(t-c))-D/(10*(b-2)*(2*b-1)))==0
assert s.cancel(t-c+b*(b+1)*I/(2*(b-1)**2*D))==0
assert s.cancel(val(F,c)-b**3*(b-2)*(b+1)**2*(2*b-1)*P/(12*D**4))==0
Q2=fit(old3,[val(J(P5),r)/val(F,r) for r in old3])
# The two actual masked primitives at the fourth cut force d.
fourth=(L*J(P5)-Q2*J(P4)).exquo(poly(z*z*(z-1)*(z-b)*(z-c)**2*(z-d)))
assert fourth == poly((b-1)**2*D/(5*(b-2)*(2*b-1)*P))
assert clear_guard(num(val(J(P4),d)),guard).monic()==s.Poly(h6,b).monic()
assert s.gcd(s.Poly(num(val(J(poly(z*z)*P4),d)),b),s.Poly(h6,b)).degree()==0
assert val(L,d)!=0

amp=[val(F,r) for r in old3]+[s.cancel(val(J(P4),d)/val(L,d))]
V5=poly(z-d)*P4
u5,u6=J(V5),J(poly(z)*V5)
Q5=Q2-d*L
Q6=fit(old4,[val(u6,r)/w for r,w in zip(old4,amp)])
assert all(s.cancel(val(u5,r)-w*val(Q5,r))==0 for r,w in zip(old4,amp))
for r in old4:
    assert clear_guard(s.gcd(num(val(Q5,r)),num(val(Q6,r))),guard*h6).degree()==0
# Generic fifth: pair two paid quintic reads, not the old quartic fit.
Pstar=poly(z-t)*F+P4.mul_ground(s.cancel((amp[-1]-val(F,d))*(d-t)/val(P4,d)))
JPstar=J(Pstar)
Qstar=fit(old3,[val(JPstar,r)/w for r,w in zip(old3,amp)])
assert s.cancel(val(JPstar,d)-amp[-1]*val(Qstar,d))==0
fifth=(Q5*JPstar-Qstar*u5).exquo(poly(z*z*(z-1)*(z-b)*(z-c)**2*(z-d)**2))
assert fifth == poly(-D/(6*P))
print("Exact scalar identities, guards, repeated-label reads, and fifth-cut exclusion: PASS")
