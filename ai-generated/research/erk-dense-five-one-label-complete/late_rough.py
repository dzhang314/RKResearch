"""Actual extra rough raw7 with a movable starter, and sixth-grade rank."""
import sympy as S
from itertools import combinations
Q=S.Rational
a,u,k,Z=S.symbols("a u k Z")
rs=[[],[a],[1-1/(2*a),1/(2*a)],[-2+2/a,-2/a,4],[5-4/a,4/a,-4,1]]
one=lambda A:S.ones(A.rows,1)
p=lambda c,n:c.applyfunc(lambda x:x**n)
def real(A):
 c=(A*one(A)).applyfunc(S.cancel)
 C=S.diag(*c)
 d=(A*c-p(c,2)/2).applyfunc(S.cancel)
 f=(A*d).applyfunc(S.cancel)
 return c,C,d,f
A=S.Matrix([row+[0]*(5-len(row))for row in rs])
la=-2+4/(3*a)
def feat(A,z):
 c,C,d,f=real(A)
 return S.Matrix.hstack(one(A),c,p(c,2)-la*d,p(c,3)+(2*a-(2-z)/a)*d,f-(1-z)*d).T.applyfunc(S.cancel)
E=feat(A,u)
print("actual raw6 core det",S.factor(E.det(method='domain-ge')),flush=True)
P=S.Matrix([u,u*u/2,u**3/3,u**4/4,0])
au=(E.inv()*P).applyfunc(S.cancel)
B=S.zeros(6);B[:5,:5]=A;B[5,:5]=au.T
E=feat(B,a)
aw=(E[:,:5].inv()*(S.Matrix([a,0,0,0,0])-k*E[:,5])).applyfunc(S.cancel)
R=S.zeros(7);R[:6,:6]=B;R[6,:6]=S.Matrix.hstack(aw.T,S.Matrix([[k]]))
c,C,d,f=real(R)
assert d==S.Matrix([0,-a**2/2,0,0,0,0,-a**2/2])
assert (R*p(c,2)-p(c,3)/3-2*a*d/3-la*f).applyfunc(S.cancel)==S.zeros(7,1)
assert (R*p(c,3)-p(c,4)/4-a*a*d/2+2*a*f-(2*f-C*f)/a).applyfunc(S.cancel)==S.zeros(7,1)
assert (R*f-f+C*f).applyfunc(S.cancel)==S.zeros(7,1)
print('f7 true',S.factor(f[6]),flush=True)
names=('d','f','Cf','C2f','LCf','pure','df')
M=S.Matrix.hstack(d,f,C*f,C*C*f,R*C*f,R*p(c,4)-p(c,5)/5,d.multiply_elementwise(f))[1:,:]
D0=S.factor(M[:,[0,1,2,3,4,6]].det(method="domain-ge"))
assert S.cancel(D0+a**9*k*u**3*(u-2)**3*(u-1)**2/(64*(a-2)))==0
print("true late-rough rank minor",D0)
