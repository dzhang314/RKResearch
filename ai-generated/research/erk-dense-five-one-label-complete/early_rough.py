"""Exact two-rough equal-defect dense-five head and literal sixth-grade rank."""
import sympy as S
from itertools import combinations
Q=S.Rational
u,w,k,T,X=S.symbols('u w k T X')
rows=[[],[2],[Q(3,4),Q(1,4)],[-1,-1,4],[6,3,-8,1]]
def matrix(rows):
 n=len(rows)
 return S.Matrix([r+[0]*(n-len(r)) for r in rows])
A0=matrix(rows)
one=lambda A:S.ones(A.rows,1)
p=lambda c,n:c.applyfunc(lambda z:z**n)
def real(A):
 c=(A*one(A)).applyfunc(S.cancel)
 C=S.diag(*c)
 d=(A*c-p(c,2)/2).applyfunc(S.cancel)
 f=(A*d).applyfunc(S.cancel)
 return c,C,d,f
def feat(A,z):
 c,C,d,f=real(A)
 M=S.Matrix.hstack(one(A),c,p(c,2)+Q(4,3)*d,p(c,3)+(3+z/2)*d,f-(1-z)*d)
 return M.T.applyfunc(S.cancel)
def true(z):
 return S.Matrix([z,z*z/2,z**3/3,z**4/4,0])
Mu=feat(A0,u)
Mdet=S.factor(Mu.det(method='domain-ge'))
print('actual low determinant at sixth',Mdet,flush=True)
bu=(Mu.inv()*true(u)).applyfunc(S.cancel)
print('row6',list(map(S.factor,bu)),flush=True)
A=S.zeros(6);A[:5,:5]=A0;A[5,:5]=bu.T
Mw=feat(A,w)
bw=(Mw[:,:5].inv()*(true(w)-k*Mw[:,5])).applyfunc(S.cancel)
R=S.zeros(7);R[:6,:6]=A;R[6,:6]=S.Matrix.hstack(bw.T,S.Matrix([[k]]))
c,C,d,f=real(R)
assert d==S.Matrix([0,-2,0,0,-2,0,0])
assert (R*p(c,2)-p(c,3)/3-Q(4,3)*d+Q(4,3)*f).applyfunc(S.cancel)==S.zeros(7,1)
assert (R*p(c,3)-p(c,4)/4-2*d+3*f+C*f/2).applyfunc(S.cancel)==S.zeros(7,1)
assert (R*f-(f-C*f)).applyfunc(S.cancel)==S.zeros(7,1)
g=R*C*f
h=R*p(c,4)-p(c,5)/5
D=d.multiply_elementwise(f)
names=['d','f','Cf','C2f','LCf','pure','df']
Z=S.Matrix.hstack(d,f,C*f,C*C*f,g,h,D)[1:,:].applyfunc(S.cancel)
D0=S.factor(Z[:,[0,1,2,3,4,5]].det(method="domain-ge"))
D1=S.factor(Z[:,[0,1,2,3,4,6]].subs(w,u).det(method="domain-ge"))
assert S.cancel(D0+8*k*u**3*(u-2)**3*(u-1)**2*(u-w)/5)==0
assert S.cancel(D1-2*k*u**4*(u-2)*(u-1)**2*(3*u*u-15*u+20))==0
print("true early-rough rank minors, distinct/repeated",D0,D1)
# Honest endpoint aggregated at scalar labels and remaining actual f contrast.
cl=[0,1,2,u,w]
def card(x0):
 others=[y for y in cl if y!=x0]
 return S.integrate(S.prod(X-y for y in others),(X,0,T))/S.prod(x0-y for y in others)
b1,b_u,b_w=map(card,[1,u,w])
F0=S.factor(-b1*f[2]+(u-2)*b_u*f[5]+(w-2)*b_w*f[6])
print('actual endpoint f complement at k=0',S.factor(F0.subs(k,0)),flush=True)
print('actual endpoint f complement slope',S.factor(S.diff(F0,k)),flush=True)
assert S.cancel(F0.subs(k,0)-T**3*(3*T**2-15*T+20)/30)==0
