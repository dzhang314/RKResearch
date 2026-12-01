"""Original five-row old bank: true rough fifth row, rank penalty, and gauge."""
import sympy as s
F=s.Rational
Y,a,b,rho,r,z=s.symbols("Y a b rho r z")
f=s.factor
v=lambda w:w.applyfunc(f)
def check(x):
    assert f(x)==0,x
def I(p):
    return s.integrate(p,(Y,0,Y))
def save(t,X):
    return t.subs(Y,X)
def col(xs,x):
    u=s.prod(Y-y for y in xs if y!=x)
    return u/u.subs(Y,x)
old=[s.S.Zero,a,b]
mass=[f(save(I(col(old,x)),rho))for x in old]
u=f(rho**3/(6*a*mass[2]))
A=s.zeros(4)
A[1,0]=a
A[2,0]=b-u; A[2,1]=u
A[3,:3]=s.Matrix([mass])
x=s.Matrix([*old,rho])
x2=x.applyfunc(lambda a:a*a)
D=v(A*x-x2/2)
E=v(A*x2-x.applyfunc(lambda a:a**3)/3)
L=v(A*D)
C=s.diag(*x)
g=-(3*b-2*rho)/rho
k=-2*(3*a*b+a*rho-2*b*rho)/(3*a*rho)
assert v(C*D-a*D-g*L)==v(E-F(2,3)*a*D-k*L)==s.zeros(4,1)
assert all(f(t)!=0 for t in [mass[2],D[1],D[2],L[2],g])
M=s.Matrix.hstack(s.ones(4,1),x,x2,D)
m=f(M.det())
assert m!=0
M1=v(M.inv())
zL=(r-a)*z/g
last=v(s.Matrix([[r,r*r/2+z,r**3/3+F(2,3)*a*z+k*zL,zL]])*M1)
d3=v(C*x2)
Q=v(A*L)
def decomp(v0):
    c=v(M1*v0)
    return sum(c[i]*Y**i for i in range(3)),c[3]
def pred(v0):
    Q0,k0=decomp(v0)
    return f(save(Q0,r)+z*k0)
den=f(zL-pred(L))
assert f(den.subs(z,0))!=0
def de(v0,w0):
    p0,_=decomp(v0)
    pL,_=decomp(L)
    return f(p0-pL*(w0-pred(v0))/den)
E5=f(de(s.zeros(4,1),1))
assert E5!=0
assert s.rem(E5,Y*(Y-rho),Y)==0
check(de(D,z));check(de(L,zL))
for i in range(3):
    check(de(x.applyfunc(lambda t:t**i),r**i)-Y**i)
sig=f(Y**3-de(d3,r**3))
assert s.rem(sig,Y*(Y-rho),Y)==0
zeta=f(Y-sig/(Y*(Y-rho)))
check(zeta.subs(z,0)-r)
check(s.diff(zeta,z).subs(z,0)+2*rho*(r-a)*(r-b)/(a*r*(3*b-2*rho)*(r-rho)))
cc=f(de(C*L,r*zL))
check(cc-(r-b)*zL*E5)
J=f(de(Q,(last*L)[0]))
check(J.subs(Y,rho)+a*rho**3/12)
HQ=f(de(C*Q,r*(last*L)[0]))
omega=f((HQ-rho*J)/(Y*(Y-rho)))
assert not omega.has(Y)
check(s.diff(J,z).subs(z,0)+Y*rho*(Y-rho)*(r-a)*(r-b)/(3*r*(3*b-2*rho)*(r-rho)))
check(s.diff(omega,z).subs(z,0)+rho*(r-a)*(r-b)*(2*r-5*rho)/(6*r*(3*b-2*rho)*(r-rho)))
# Repeated clocks match original actual rows, not a polynomial-only decoder.
# The old framework in this proof has distinct 0,a,b,rho; r can be a or b.
for site in [1,2]:
    y=x[site]
    base=last.subs(z,0).subs(r,y).applyfunc(f)
    new=last.subs(r,y).applyfunc(f)
    l=z/D[site]
    assert v(new-(1-l)*base-l*A[site,:])==s.zeros(1,4)
    assert f(den.subs(r,y)-(1-l)*den.subs(z,0).subs(r,y))==0
    assert f(den.subs(z,0).subs(r,y))!=0
print("literal four-row frame determinant:",m)
print("old decoder fifth denominator at z=0:",f(den.subs(z,0)))
print("exact distinct-clock moving cubic root derivative:",f(s.diff(zeta,z).subs(z,0)))
print("exact actual mixed-depth-five coefficient derivative:",f(s.diff(omega,z).subs(z,0)))
print("both exact equal-clock similarity rows and their collision pivots paid")
print("PASS: true rough-fifth sensitivity, extra quartic line, and separate equal-clock gauges")
