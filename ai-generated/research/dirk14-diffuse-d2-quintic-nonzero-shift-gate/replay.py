#!/usr/bin/env python3
import sympy as s
x,t,z=s.symbols("x t z")
fac=s.factor
def eq(a,b=0):assert fac(a-b)==0,(a,b)
L=[z]
alpha=(2*z+1)/(6*z)
L.append(fac((1-4*z)/(12*(alpha-s.Rational(1,4)))))
L.append(fac((3-14*z-21*L[1]+8*z*z)/(60*(alpha-s.Rational(1,5)))))
L.append(fac((2-11*z-14*L[1]+12*z*z-22*L[2]+15*z*L[1])/(60*(alpha-s.Rational(1,6)))))
eq((1-4*z).subs(z,-2),9)
eq((3-14*z-21*L[1]+8*z*z).subs(z,-s.Rational(5,4)),243)
eq((2-11*z-14*L[1]+12*z*z-22*L[2]+15*z*L[1]).subs(z,-1),1600)
inv=[s.S.One]
rev=[s.S.One,-1,*L]
for k in range(1,6):
    inv.append(fac(-sum(rev[j]*inv[k-j]for j in range(1,k+1))))
m=[];J=[];C=[]
for k in range(5):
    mk=x**k-x**(k+1)-sum(L[j]*x**(k-1-j)for j in range(k))
    jk=sum(co*x**(p[0]+1)/s.Integer(p[0]+2)for p,co in s.Poly(mk,x).terms())
    ck=sum(co*inv[j]*x**(p[0]-j-1)for p,co in s.Poly(jk,x).terms()if p[0]>0 for j in range(p[0]))
    m.append(mk.subs(x,t));J.append(jk.subs(x,t));C.append(ck.subs(x,t))
Mat=s.Matrix([[m[k],-J[k],t**k,-L[k]]for k in range(4)])
col=s.Matrix([-c for c in C[:4]])
D=fac(Mat.det(method="domain-ge"))
N=[]
for j in range(4):
    M=Mat.copy()
    M[:,j]=col
    N.append(fac(M.det(method="domain-ge")))
ee=t**2*z**5*(z-1)**11*(4*z-1)*(2*t*z+t+z-1)**2/(180*(z+1)**2*(z+2)**6*(4*z+5)**4)
eq(N[0]*D-N[1]*N[2],ee)
tt=(1-z)/(2*z+1)
dd=z**3*(z-1)**8*(4*z-1)*(5*z+1)*(8*z+1)/(30*(z+1)*(z+2)**3*(2*z+1)**5*(4*z+5)**2)
eq(D.subs(t,tt),dd)
for j in [0,2,3]:eq(N[j].subs(t,tt))
ll=-(2*z+1)*(4*z-1)/((z-1)*(8*z+1))
eq((N[1]-D*ll).subs(t,tt))
eq((C[4]-ll*J[4]).subs(t,tt))
print("Original four-by-four bilinearity, regular pivots, zero self and the independent fifth quotient equation passed.")
z0,t0=-s.Rational(1,8),s.Rational(3,2)
A=Mat.subs({z:z0,t:t0});B=col.subs({z:z0,t:t0})
assert A.rank()==3 and A.row_join(B).rank()==4
z0,t0=-s.Rational(1,5),s.S(2)
A=Mat.subs({z:z0,t:t0});B=col.subs({z:z0,t:t0})
g=s.symbols("g")
assert A.rank()==3 and A.row_join(B).rank()==3
assert A*s.Matrix([3*g/2,3*(g+1)/2,g,0])==B
eq((C[4]-s.Rational(3,2)*J[4]).subs({z:z0,t:t0}))
print("Both named singular original augmented ranks and the consistent singular fifth equation passed.")
ro=(2*z+1)/(8*z+1)
mom=[sum(inv[j]*tt**(k-1-j)for j in range(k))-ll*tt**k for k in range(7)]
expect=[(4*z-1)/(z-1),2,3,-4*(z-1),10*(z-1)**2/(z+2),
        -60*(z-1)**3/((z+2)*(4*z+5)),70*(z-1)**4/((z+1)*(z+2)*(4*z+5))]
for a,b in zip(mom,expect):eq(a,ro*b)
print("The seven genuine scalar contact moments are exactly the stated rational vector.")
