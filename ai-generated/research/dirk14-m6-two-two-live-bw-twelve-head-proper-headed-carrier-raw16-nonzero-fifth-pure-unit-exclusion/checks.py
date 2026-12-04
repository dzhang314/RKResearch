"""Exact arbitrary-fifth-diagonal perturbation for the two actual interpositions."""
import sympy as s
from sys import argv
direct=argv[1:]==['direct']
assert direct or argv[1:]==['fast']
e,nu,K,Hp,Hr,Hv,be,F,G,pv,zv,g,p,lam,lv=s.symbols(
    "epsilon nu T Hv_carrier Hr Hv beta F G residual_v residual_z g q lambda_x lambda_v")
Up,Ur=F*be+G*Hp,G*Hr
if direct:
    c=s.Matrix([-Ur,Up])
    cp,cr=(c*lam/(s.Matrix([Hp,Hr]).T*c)[0]).applyfunc(s.cancel)
else:
    cp,cr=(s.Matrix([[Hp,Hr],[Up,Ur]]).inv()*s.Matrix([lam,0])).applyfunc(s.cancel)
Bx=-F/G
kap=(be*g-Hp*p)/Up
dr=-Hr*p-kap*Ur
def same(a,b):assert s.cancel(a-b)==0
same(cr*dr,lam*(g/Bx-p)) # unity on H, zero carrier vector
if direct:
    M=s.Matrix([[s.Symbol("own"),0,0],[s.Symbol("earlier"),e,0],[s.Symbol("earlier2"),K,nu]])
    C=s.Matrix([[cp,lv/Hv,cr]])
    s1=(C*M*s.Matrix([0,Hv*pv,dr]))[0]
else:
    s1=lv*e*pv+cr*(K*Hv*pv+nu*dr)
same(s1,(lv*e+cr*K*Hv)*pv+lam*nu*(g/Bx-p))
print("Pure carrier: applying the true triangular matrix keeps both carrier rows and adds the literal fifth-diagonal term.")

Hz,lz=s.symbols("Hz lambda_z")
if direct:
    M=s.Matrix([[e,0],[K,nu]])
    s2=(s.Matrix([[lv/Hv,lz/Hz]])*M*s.Matrix([Hv*pv,Hz*zv]))[0]
else:
    s2=lv*e*pv+lz*(K*Hv/Hz*pv+nu*zv)
same(s2,(lv*e+lz*K*Hv/Hz)*pv+lz*nu*zv)
# At normalized z=0 only the earlier moment differences survive.
d0,d1,b,a,k=s.symbols("d0 d1 b a k")
same(k*(k+1)*((1/(k+1)-b)*d1-a*d0),
    k*(1-b*(k+1))*d1-k*a*(k+1)*d0)
assert s.Poly(k*(1-b*(k+1)),k).as_expr()!=0
print("Literal unit: the arbitrary fifth diagonal changes only the earlier tap coefficient; the zero-clock moment determinant is unchanged.")
