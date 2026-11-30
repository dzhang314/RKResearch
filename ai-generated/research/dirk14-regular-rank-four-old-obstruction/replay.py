"""Exact rational-function certificate for the two possible seventh rows."""
from sympy import Poly, QQ, Rational as Q, cancel, factor, symbols

x,u,l=symbols("x u l")
F=QQ.frac_field(u,l)
def P(e):
    return Poly(e,x,domain=F)
J=lambda p:p.integrate()
X,Y=P(x),P(x-1)
p0=P(x*(x*x-x+Q(1,5)))
U=P(u+l*x)
beta=Q(1,4)-l
K=J(p0)-U*p0
M4=K.mul_ground(1/beta)
M=Y*M4
L=M.exquo(X)
al=beta/(u+l)
p=p0+M4*al
H=p-L*al
Hi=H.invert(L)
T1=(J(X*H)*Hi).rem(L)
R=(J(J(p))*Hi).rem(L)
S=(J(X*Y*H)*Hi).rem(L)
assert T1.degree()<=2
V=J(J(p))-H*R-Y*(J(X*H)-H*T1)
W=J(X*Y*H)-H*S
a=V.exquo(L)
b=W.exquo(L)
d=(4*l-1)/(120*(l+u)**2)
A=P((-24*l*u-7*l+36*u*u-12*u-5)*x*x
    +Q(3,2)*(24*l*u+4*l-48*u*u+14*u+3)*x
    +3*u*(-4*l+12*u-3))
B=P(-5*(3*u-1)*(4*u+1)*x*x
    +Q(3,2)*(72*u*u-10*u-3)*x-3*u*(16*u-3))
assert a==A.mul_ground(d) and b==B.mul_ground(d)
assert cancel(a.resultant(b)-u**2*(4*l-1)**4/(921600*(l+u)**6))==0
print("both literal dirty-seventh gates, with nonzero regular quadratic resultant")

q=Y*p
r=X*(q-M*al)
g=M*J(q)-J(M)*q
h=M*J(r)-J(M)*r
q1=(4*l-1)*(5*x*x-5*x)+4*l-2
q2=(60*u+5)*x*x-60*u*x+12*u
assert g==X**4*Y**4*P(q1/(150*(4*l-1)))
assert h==-X**4*Y**4*P(q2/(450*(4*l-1)))
D=5*x*x-5*x+1
v,z=symbols("v z")
ls=(5*v*v-5*v+2)/(4*(5*v*v-5*v+1))
us=-5*v*v/(12*(5*v*v-5*v+1))
assert cancel(q1.subs(x,v).subs(l,ls))==0 and cancel(q2.subs(x,v).subs(u,us))==0
# A separated clean hit always has a repeated dirty scalar clock.
assert cancel((K.exquo(X).as_expr()).subs({l:ls,u:us},simultaneous=True)
              +(x-v)*(3*x*x-2*x*v-2*x+v)/(12*(5*v*v-5*v+1)))==0
f=20*l*x*x-8*l*x+24*u*x-12*u-5*x*x+4*x
k=20*l*x*x-12*l*x+4*l+20*u*x-8*u-5*x*x+4*x
assert J(M)==X**2*Y**2*P(f/(30*(4*l-1)))
assert J(r)-X*J(q)==X**3*Y**2*P(k/(120*(l+u)))
assert cancel(f.diff(u)*k.diff(l)-k.diff(u)*f.diff(l)-16*(x-1)**2*(5*x-3))==0
assert cancel(f*(k.diff(u)-k.diff(l))-k*(f.diff(u)-f.diff(l))+16*(x-1)**2*(5*x-3)*(u+l))==0
assert cancel(f.subs(x,Q(3,5))-Q(3,5)*(4*l+4*u+1))==0
assert cancel(k.subs(x,Q(3,5))-(20*l+20*u+3)/5)==0
print("the separated second clean is a collision; actual unsquared collision is impossible")
