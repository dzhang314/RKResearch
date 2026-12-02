"""Two actual fourth-word residuals at the next regular site."""
from sympy import QQ,factor
from sympy.polys.fields import field
F,s,t,r,w,h=field('s t r w h',QQ);o=F(1)
M=s**3/(6*(s-1))
g=s**3*(t-1)/((s-1)*t*t*(3*s-2*t))
Fc=lambda y:((s-y)*w-(y-1)*s*s/4)/(s-1)
Ec=lambda y:2*(s-1)*Fc(y)+M*(y-1)
assert Ec(s)==s*s*(3-2*s)/6 and Fc(s)==-s*s/4
a=(g*t*t/2+2*Fc(t))/s
assert g*t*t*(3*s-2*t)/6==M*(t-1)
assert -2*Fc(t)+a*s*s==g*t**3/3+Ec(t)
def ip(Y,v):
    a,b,c=Y; x,y,z=v
    return lambda p:x*(p-b)*(p-c)/((a-b)*(a-c))+y*(p-a)*(p-c)/((b-a)*(b-c))+z*(p-a)*(p-b)/((c-a)*(c-b))
G=ip((o,s,t),(2*(s*s-1)*w,s*s/2-s**4/4,-2*Fc(t)+a*s**3-g*t**4/4))
P=ip((o,s,t),(w*s*s/3,F(0),a*M*(s-1)))
q=h*r*r/2+2*Fc(r); p=h*r**3/3+Ec(r)+2*Fc(r)
u=(t*q-p)/(s*(t-s));v=(p-s*q)/(t*(t-s))
assert u*s+v*t==q and u*s*s+v*t*t==p
A=-2*Fc(r)+u*s**3+v*t**3-h*r**4/4-G(r)
B=M*(u*(s-1)+v*(t-1)/g)-P(r)
for x in (A,B):
    assert x.diff(w)==0
    assert x.diff(h).diff(h)==0
assert B*A.diff(h)-A*B.diff(h)==r*r*s**4*(r-1)*(r-s)*(r-t)**2/(24*(s-1)*(3*s-2*t))
assert factor(A.as_expr().subs(r.as_expr(),0)
              + (s**3*t*(5*s-4*t)/(12*(s-1)*(3*s-2*t))).as_expr())==0
assert factor(B.as_expr().subs(r.as_expr(),0)
              - (s**3*t*(s-2*t)/(18*(s-1)*(3*s-2*t))).as_expr())==0
print('Original second ratio and two fourth-word residuals, undivided third cross and strict zero alternative')
