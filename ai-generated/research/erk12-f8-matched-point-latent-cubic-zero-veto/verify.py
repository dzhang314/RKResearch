"""Actual origin and second-ear quartic residuals, without forcing scalar f_t live."""
from sympy import QQ, factor, resultant
from sympy.polys.fields import field
K,u,s,t,h=field('u s t h',QQ)
o=K(1)
f1=-u/4
eta=-2+4/(3*u)
A=s*s*(3-2*s)/(2*u)
B=s*s*(s-1)
fs=-u*u*A/2
assert fs==u*s*s*(2*s-3)/4
assert u*A+B==s*s/2
assert u*u*A+B-s**3/3==eta*fs
g1=(u*u/2-o/4)/f1
assert g1==1/u-2*u
q_s=(A*u**3+B-s**4/4)/fs
Q=lambda x:g1+(q_s-g1)*(x-1)/(s-1)
H=lambda x:-(x-1)/(2*s-3)
assert f1*B==H(s)*fs

# Later recipient with actual f-value h, old-u tap a and solved old1/s taps.
def row(y):
    a=-2*h/(u*u)
    q=(y**3/3+4*h/(3*u)-y*y/2-2*h/u)/(s*(s-1))
    b=y*y/2+2*h/u-s*q
    assert a*u+b+s*q==y*y/2
    assert a*u*u+b+s*s*q-y**3/3==eta*h
    assert a*(-u*u/2)==h
    return a,b,q
a,b,q=row(K(0))
r0=(b*f1+q*fs)/h-H(K(0))
r1=(a*u**3+b+s**3*q)/h-Q(K(0))
assert r0==-s*(2*s-1)/(3*(2*s-3))
assert (r1+1/(4*u)).numer.as_expr().subs(s.as_expr(),QQ(1,2))==0
assert factor(r1.as_expr().subs(s.as_expr(),QQ(1,2))+1/(4*u.as_expr()))==0
print("Live original after-one zero: scalar h-ratio",(factor(r0.as_expr())),
      "and separate G-ratio defect at s=1/2",factor(r1.as_expr().subs(s.as_expr(),QQ(1,2))))

a,b,q=row(t)
r0=b*f1+q*fs-h*H(t)
r1=a*u**3+b+s**3*q-t**4/4-h*Q(t)
P=-4*(2*s*s-s-3*t)*h+t*t*u*(2*s-3)*(2*s*t-3*s-t)
R=-4*(4*s*s-3*s*t-5*s+3*t)*h+t*t*u*(2*s-3)*(4*s*t-6*s-3*t*t+4*t)
assert P==r0*12*(2*s-3)
assert R==r1*12*u*(2*s-3)
res=resultant(P.as_expr(),R.as_expr(),h.as_expr())
assert K.from_expr(res)==-36*t*t*u*(s-t)**2*(2*s-3)*(t-1)
print("Undivided original second-ear resultant, including h=0:",factor(res))
