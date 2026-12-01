"""Investigate two independently movable late old clocks in a dense-F5 head."""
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
assert S.factor(p[:,:5].det())!=0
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
assert S.cancel(gg+8*k*u**3*(u-2)**3*(u-1)**2*(u-w)/3645)==0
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
assert S.cancel(F0.subs(k,0)-theta**3*(3*theta**2-15*theta+20)/90)==0
assert S.discriminant(3*theta**2-15*theta+20,theta)==-15
print("actual truthful endpoint constant",S.factor(F0.subs(k,0)),flush=True)
