"""Exact guarded k != 0 low-K third scalar identity and fourth collision."""
from sympy import QQ, cancel, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring

F,r,c=field("r c",QQ)
Z,O=F.zero,F.one
P,t=ring("t",F)


def ev(p,y):
    return sum((a*(y**i if i else O) for (i,),a in p.items()),Z)


def J(p):
    return sum((a*t**(i+1)/(i+1) for (i,),a in p.items()),P.zero)


D=r*r-4*r+1
A=r*(r+1)/(2*r-1)+c*r
B=-(r*r-r+1)/(2*r-1)-c*(r+1)
H=A*t+B*t*t+c*t**3
sr=r**3*(2-r)/(2*r-1)
assert ev(H,O)==O and ev(H,r)==sr
JH=J(H)
g=(-ev(JH,r)/sr+ev(JH,O))/(r-1)
f=-ev(JH,O)-g
k=c*(O/4+g)
assert g==-D/(2*(r-2)*(2*r-1))
assert k==3*c*r/(4*(r-2)*(2*r-1))
z=-A*f/(k*r)
C=t*(t-1)*(t-r)*(t-z)
assert JH+H*(f+g*t)==k*C

JC=J(C)
Q1=-ev(JC,O)
Qr=-ev(JC,r)/sr
q1=(Qr-Q1)/(r-1)
q0=Q1-q1
M=c*(2*r-1)*D+r**3+1
res=ev(JC,z)+ev(H,z)*(q0+q1*z)
assert res==-z*(z-1)*(z-r)*A*A*M*M/(405*c*c*r**4)
print("Exact third scalar residual reduces to a single guarded real square.")

R0=A*q0/C.get((1,),Z)
assert f*R0-k*q0==Z
p1=g*R0+f/5-k*q1
rr,cc=symbols("r c")
c0=(-(r**3+1)/((2*r-1)*D)).as_expr()


def sp(q):
    return cancel(q.as_expr().subs(cc,c0))


assert cancel(sp(z)+rr*(rr+1)/(rr*rr-4*rr+1))==0
assert sp(p1+g*z/5)==0
assert cancel(sp(ev(H,z))-rr**3*(rr-2)*(rr+1)**2*
              (5*rr*rr-14*rr+5)/(rr*rr-4*rr+1)**4)==0
print("Guarded square root forces FR-kQ=(g/5)t(t-z); every fourth root is already used, irrespective of polar slope.")
