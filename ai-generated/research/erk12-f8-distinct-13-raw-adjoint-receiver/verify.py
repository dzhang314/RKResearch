"""Exact two literal four-row eliminations in the shifted true adjoint frames."""
import sympy as S
Q=S.Rational
F=S.factor
w,s,z,a,k=S.symbols('w s z a k')
def eq(a,b=0):
    assert F(a-b)==0,(a,b)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))
def affine_det(f,g):
    assert S.Poly(f,a).degree()<=1 and S.Poly(g,a).degree()<=1
    return F(f.diff(a)*g-g.diff(a)*f)
def fit(data):
    return F(S.interpolate(data,w))
def val(f,x):
    return F(f.subs(w,x))

# a = G/D_* at the fourth; the zero-second row calibrates M on
# both the first live nominal family and its actual defect input.
R=-2*(z-s)/((s-1)*z*z*(2*z-3))
B2=Q(2,3)+(w-1)/(3*(s-1))
K0=(w-1)/(2*(1-s))
eq(R*z*z*(2*z-3)/6+val(B2,z)-1)
B3=fit([(1,Q(1,2)),(s,1),(z,1+R*(z*z/2-z**4/4))])
q31=-(R*z*z/2+1)/2
q32=val(K0,z)-q31
K1=fit([(1,0),(s,-Q(1,2)),(z,q31+s*q32)])
U=a*w*w/2+1
v=(B2-1+a*w*w*(2*w-3)/6)/(z-1)
q43=v/(R*z)
q41=-(U-v)/2
q42=K0-q41-q43
eq(-2*q41+R*z*q43,a*w*w/2+1)
eq(-2*q41+R*z*z*q43,a*w**3/3+B2)
eq(q41+q42+q43,K0)
# Nominal cubic is target minus actual here.
fc=F(a*w**4/4+B3-(-2*q41+R*z**3*q43))
gc=F(q41+s*q42+z*q43-K1)
eq(-affine_det(fc,gc),w*w*(s-w)*(w-z)**2*(w-1)/(4*(2*z-3)))
print('Zero second weight: original cubic/unit-defect wedge forces a fourth-label collision')

# Live second weight; z may still have zero mass. Calibrate the first
# two genuine nominal input maps as an affine function of the true K0.
R=-2*(2*k*(s-1)+1)/s**2
K0=k*(w-1)
B2=Q(2,3)+(Q(1,3)+R*s*s*(3-2*s)/6)*(w-1)/(s-1)
def first2(y,T):
    b2=val(B2,y)
    V=(b2-1+T*y*y*(2*y-3)/6)/(s-1)
    return F(-(1+T*y*y/2-V)/2),F(V/(R*s))
u3,v3=first2(z,a)
B=(2*k-1)*z-3*k*s
N=(2*k*k*s+2*k*s-2*k+1)*z-2*k*k*s+k*s
eq(u3+v3-val(K0,z),(a*z*z*B-2*N)/(6*(2*k*s-2*k+1)))
eq(N.subs(z,3*k*s/(2*k-1)),2*k*s*(k+1)*(3*k*s-2*k+1)/(2*k-1))
assert F(B.subs({k:-1,z:s}))==0
eq(B.subs(z,1),-(3*k*s-2*k+1))
Rz=2*N/(z*z*B)
u3,v3=first2(z,Rz)
B3=fit([(1,Q(1,2)),(s,1+R*(s*s/2-s**4/4)),
        (z,-2*u3+R*s**3*v3-Rz*z**4/4)])
K1=fit([(1,0),(s,val(K0,s)),(z,u3+s*v3)])
T=S.Matrix([[-2,R*s,Rz*z],[-2,R*s*s,Rz*z*z],[1,1,1]])
eq(T.det(),-8*k*k*(2*k-1)*(z-s)*(s-1)*(z-1)/(z*B))
coeff=[F(x) for x in T.inv()*S.Matrix([a*w*w/2+1,a*w**3/3+B2,K0])]
fc=F(dot(coeff,[-2,R*s**3,Rz*z**3])-a*w**4/4-B3)
gc=F(dot(coeff,[1,s,z])-K1)
eq(affine_det(fc,gc),k*s*w*w*(s-w)*(w-z)**2*(w-1)/(4*B))
print('Live second weight: exact third guard, actual donor determinant and fourth-label collision')

eq(R.subs(k,0),-2/s**2)
eq(B2.subs(k,0),2*w/3)
eq(R.subs(k,Q(1,2)),-2/s)
eq(K0.subs(k,Q(1,2)),(w-1)/2)
print('Both singular live branches have the exact homogeneous starting profiles')
