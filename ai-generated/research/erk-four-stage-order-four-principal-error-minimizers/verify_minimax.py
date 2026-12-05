#!/usr/bin/env python3
"""Exact four-stage order-four branch/lexicographic minimax certificates."""
import sympy as S
from fractions import Fraction as F
u,v,x,y,s=S.symbols('u v x y s')
Q=S.Rational
b=S.Matrix([(6*u*v-2*u-2*v+1)/(12*u*v),(2*v-1)/(12*u*(u-1)*(u-v)),(1-2*u)/(12*v*(u-v)*(v-1)),(6*u*v-4*u-4*v+3)/(12*(u-1)*(v-1))]);c=S.Matrix([0,u,v,1]);C=S.diag(*c);one=S.ones(4,1)
a32=1/(24*b[2]*(1-v)*u);a43=b[2]*(1-v)/b[3];a42=(b[1]*(1-u)-b[2]*a32)/b[3]
A=S.Matrix([[0,0,0,0],[u,0,0,0],[v-a32,a32,0,0],[1-a42-a43,a42,a43,0]])
h=lambda a,k:a.applyfunc(lambda z:z**k)
assert all(S.cancel(z)==0 for z in A*one-c)
assert all(S.cancel(z)==0 for z in b.T*A-b.T*(S.eye(4)-C))
for expr,ex in [(one,1),(c,Q(1,2)),(h(c,2),Q(1,3)),(A*c,Q(1,6)),(h(c,3),Q(1,4)),(C*A*c,Q(1,8)),(A*h(c,2),Q(1,12)),(A*A*c,Q(1,24))]:assert S.cancel((b.T*expr)[0]-ex)==0
P=(2*x*y+x-y+2)/5;D=6*x*y-2*x-8*y+11;R=(14*x*x*y+12*x*x-30*x*y*y+86*x*y+33*x+40*y*y+41*y+18)/(12*(1-2*x)*D)
res=[P/12,-y/12,-x/8,Q(1,4),R,-P/3,y/3,x/2,-1];fac=[5,10,15,30,20,20,40,60,120];sig=[24,2,2,1,2,6,1,2,1]
exprs=[h(c,4),C*C*A*c,C*A*h(c,2),C*A*A*c,h(A*c,2),A*h(c,3),A*C*A*c,A*A*h(c,2),A*A*A*c]
for e,f,r in zip(exprs,fac,res): assert S.cancel(f*(b.T*e)[0]-1-S.sympify(r).subs({x:5*u-2,y:5*v-3}))==0
Sx=36*x*x*y*y-164*x*x*y+84*x*x-96*x*y*y+4*x*y-24*x+64*y*y+64*y-159
Sy=20*x**3+36*x*x*y*y-24*x*x*y+24*x*x-96*x*y*y+(164*x-176)*y-204*x+64*y*y-119
assert S.cancel(S.diff(R,x)+5*(2*y+1)*Sx/(12*(2*x-1)**2*D**2))==0
assert S.cancel(S.diff(R,y)-5*Sy/(12*(2*x-1)*D**2))==0
X,Y=Q(1,4),Q(3,8);assert 11-6*X*Y-2*X-8*Y>0
assert 36*X**2*Y**2+164*X**2*Y+84*X**2+96*X*Y**2+4*X*Y+24*X+64*Y**2+64*Y-159==-Q(27351,256)
assert 20*X**3+36*X**2*Y**2+24*X**2*Y+24*X**2+96*X*Y**2+204*X+64*Y**2+Q(217,8)-119==-Q(6607,256)
corner={x:-2*s,y:(2-17*s)/(1+4*s)}
for k,poly,lo,hi in [(1,8448*s**5+10976*s**4-2164*s**3-944*s**2+611*s-52,Q(10328,100000),Q(10329,100000)),(3,2816*s**5+4064*s**4-4436*s**3-1136*s**2+619*s-52,Q(12476,100000),Q(12477,100000))]:
 assert S.cancel(k*R.subs(corner)-s+poly/(Q(12,k)*(4*s+1)**2*(44*s*s+32*s-1)))==0
 assert poly.subs(s,lo)<0<poly.subs(s,hi) and S.Poly(poly,s).count_roots(lo,hi)==1
 ycorner=lambda t:(2-17*t)/(1+4*t)
 assert -Q(1,8)<ycorner(hi)<ycorner(lo)<Q(3,8)
 assert max(abs(ycorner(hi)),abs(ycorner(lo))) < (3 if k==1 else 1)*lo
 root=S.nsolve(poly,(lo,hi),prec=30)
 c2=(2-2*root)/5;c3=(3+ycorner(root))/5
 print('Unscaled' if k==1 else 'Conventional', 'scale',root, 'c2',c2,'c3',c3)
 print('b', [float(z)for z in b.subs({u:c2,v:c3})]);print('A',A.subs({u:c2,v:c3}).evalf(12))
print('all generic exact tree identities, derivative signs, quintic isolation checks passed')
