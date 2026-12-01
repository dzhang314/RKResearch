"""Exact exceptional head core and actual extra-literal-horizon obstruction."""
import sympy as S
Q=S.Rational
u,w,k,theta,Y=S.symbols("u w k theta Y")
base=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[1,-3,4],[-1,6,-4,1]]
def row(v):
    return S.Matrix([[v*(4*v*v-13*v+12)/12,-3*v*v*(v-2)/4,v*v*(v-1)/3,
           -v*v*(v-3)*(v-1)/12,v*v*(v-2)*(v-1)/12]])
A0=S.zeros(6)
for i,r in enumerate(base):A0[i,:i]=S.Matrix([r]) if r else S.zeros(1,0)
A0[5,:5]=row(u)
O=S.ones(6,1)
pow=lambda v,n:v.applyfunc(lambda a:a**n)
c=A0*O;C=S.diag(*c)
d=(A0*c-pow(c,2)/2).applyfunc(S.cancel)
f=(A0*d).applyfunc(S.cancel)
rho=Q(5,3)-Q(3,2)*w
p=S.Matrix.hstack(O,c,pow(c,2),pow(c,3)-rho*d,f-(1-w)*d).T
p=p.applyfunc(S.cancel)
assert p[:,:5].det()!=0
r0=(-p[:,:5].inv()*p[:,5]).applyfunc(S.factor)
aw=(row(w)+k*r0.T).applyfunc(S.factor)
print("free-row difference",list(r0),flush=True)
A=S.zeros(7);A[:6,:6]=A0;A[6,:6]=S.Matrix.hstack(aw,S.Matrix([[k]]))
O=S.ones(7,1);c=(A*O).applyfunc(S.cancel);C=S.diag(*c)
d=(A*c-pow(c,2)/2).applyfunc(S.cancel)
f=(A*d).applyfunc(S.cancel)
assert c[5]==u and c[6]==w and d[1]==-Q(2,9) and all(x==0 for i,x in enumerate(d)if i!=1)
E=(A*pow(c,2)-pow(c,3)/3).applyfunc(S.cancel)
G=(A*pow(c,3)-pow(c,4)/4).applyfunc(S.cancel)
F=(A*f).applyfunc(S.cancel)
assert E==(Q(4,9)*d)
assert (G-(Q(2,9)*d+Q(5,3)*f-Q(3,2)*C*f)).applyfunc(S.cancel)==S.zeros(7,1)
assert (F-(f-C*f)).applyfunc(S.cancel)==S.zeros(7,1)
M=S.Matrix.hstack(d,f,C*f,C*C*f,A*C*f,A*pow(c,4)-pow(c,5)/5)[1:,:].applyfunc(S.cancel)
gg=S.factor(M.det(method='domain-ge'))
print("actual size-six pure increment determinant",gg,flush=True)
print("f_w components",S.factor(f[6]),flush=True)
# Unique weight at distinct nonstarter labels, integral from 0 to theta.
D=[0,1,2,u,w]
def card(x0):
    other=[j for j in D if j!=x0]
    P=S.prod(Y-y for y in other)
    return S.integrate(P,(Y,0,theta))/S.prod(x0-y for y in other)
b1,bu,bw=map(card,(1,u,w))
F0=S.factor(S.cancel(-b1*f[2]+(u-2)*bu*f[5]+(w-2)*bw*f[-1]))
print("actual endpoint free tap factor",S.factor(S.diff(F0,k)),flush=True)
sol=S.factor(S.solve(F0,k)[0])
print("endpoint tap k factors degree",S.Poly(S.numer(sol),u,w,theta).total_degree(),S.Poly(S.denom(sol),u,w,theta).total_degree())
print("full-head H3 determinant",S.factor(S.cancel(gg.subs(k,sol))),flush=True)
# True row-seven primitive at its own clock, not simply equal c or a single f read.
lc=S.factor((A*C*f)[6])
g4=S.factor((A*pow(c,4)-pow(c,5)/5)[6])
print("released true additional horizon",S.factor(f[6]),lc,g4,flush=True)
k0=S.factor(S.solve(f[6],k)[0])
print("k imposed by actual f=0",k0,flush=True)
D1=S.factor(lc.subs(k,k0))
D2=S.factor(g4.subs(k,k0))
print("remaining L Cf, primitive quartic after true f=0",D1,D2,flush=True)
rr=S.factor(S.resultant(S.numer(S.cancel(D1)),S.numer(S.cancel(D2)),u))
assert S.cancel(rr+w**5*(w-2)**2*(3*w*w-15*w+20)/360)==0
print("actual extra primitive resultant",rr,flush=True)
# In the former literal repeated late bank, permit supported mixing of the two v rows.
v=S.symbols("v")
vv=S.zeros(7)
vv[:6,:6]=A0.subs(u,v)
rr=Q(1)
vv[6,:6]=S.Matrix([[(4*v**3-27*v*v+38*v-12)/12,
  -3*v*(v*v-6*v+4)/4,v*(v*v-6*v+2)/3,
  -v*(v-1)*(v*v-6*v+6)/12,v*(v-4)*(v-1)**2/12,rr]])
cv=(vv*S.ones(7,1)).applyfunc(S.cancel);Cv=S.diag(*cv)
dv=(vv*cv-pow(cv,2)/2).applyfunc(S.cancel);fv=vv*dv
lc=vv*Cv*fv
g4=vv*pow(cv,4)-pow(cv,5)/5
for vv0,D in [(lc,108),(g4,90)]:
 gg=S.factor(fv[6]*vv0[5]-fv[5]*vv0[6])
 assert S.cancel(gg+v**4*(v-1)*(3*v*v-15*v+20)/D)==0
 print("original repeated-genuine rank pair",gg,flush=True)
assert row(S.Integer(0)) == S.zeros(1,5)
assert row(S.Integer(1)) == S.Matrix([[Q(1,4),Q(3,4),0,0,0]])
c=A0*S.ones(6,1);d=(A0*c-pow(c,2)/2).applyfunc(S.cancel)
skip=(pow(c,3)+Q(4,3)*d-3*pow(c,2)+2*c).applyfunc(S.cancel)
assert list(skip[:5,0]) == [0]*5 and S.cancel(skip[5]-u*(u-1)*(u-2))==0
P=Y*(Y-1)*(Y-2)
J=lambda w:S.integrate(w,(Y,0,theta))
assert S.factor(J(P))==theta**2*(theta-2)**2/4
assert J(Y*P).subs(theta,2)==-Q(4,15)
assert S.cancel(J(Y*P)/J(P)-theta*(12*theta*theta-45*theta+40)/(15*(theta-2)**2))==0
print("true singular w=2 row feature and repeated-u nodal moment verified")
