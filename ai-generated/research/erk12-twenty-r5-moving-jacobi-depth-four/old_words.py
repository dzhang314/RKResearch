"""Symbolic replay of genuine old quadratic, cubic, and depth-four word spaces."""
import sympy as S
Q=S.Rational
Y,a,b,R,t=S.symbols('Y a b rho r',real=True)
sn=lambda u:S.factor(u)
def vv(u):
    return u.applyfunc(sn)
def I(p):
    return S.integrate(p,(Y,0,Y))
cx=[S.Integer(0),a,b]
def card(xs,x):
    u=S.prod(Y-y for y in xs if y!=x)
    return u/u.subs(Y,x)
B=[sn(I(card(cx,x)).subs(Y,R))for x in cx]
k=sn(R**3/(6*a*B[2]))
A=S.zeros(5)
A[1,0]=a
A[2,0]=b-k;A[2,1]=k
A[3,:3]=S.Matrix([B])
c=S.Matrix([0,a,b,R,t])
d4=vv((A*c-c.applyfunc(lambda y:y*y/2))[:4,0])
M=S.Matrix.hstack(S.ones(4,1),c[:4,0],c[:4,0].applyfunc(lambda x:x*x),d4).T
v=vv(M.inv()*S.Matrix([t,t*t/2,t**3/3,0]))
A[4,:4]=v.T
assert vv(A*S.ones(5,1)-c)==S.zeros(5,1)
assert sn(M.det())!=0
actual=[S.Integer(0),R,t]
D=lambda w:sn(sum(card(actual,x)*w[i]for x,i in zip(actual,(0,3,4),strict=True)))
def eval_vec(p):
    return S.Matrix([p.subs(Y,y)for y in c])
def check(x):return sn(x)==0
V0=[(S.ones(5,1),S.Integer(1))]
for i in range(1,4):
    V0=[h for v,p in V0 for h in ((vv(A*v),I(p)),(vv(S.diag(*c)*v),Y*p))]
    if i<3:assert all(check(p-D(v))for v,p in V0)
sig=Y*(Y-R)*(Y-t)
j2=(2*t-R)*Y**2/6-R*t*Y/3
rawquad=[]
base=eval_vec(Y**3)
for v,p in V0:
    h=S.Poly(p,Y).coeff_monomial(Y**3)
    assert check(p-D(v)-h*sig)
    assert check(Y*p-D(S.diag(*c)*v)-h*(Y+R+t)*sig)
    e=D(vv(A*(v-h*base)))
    k0=sn(e.subs(Y,R)/j2.subs(Y,R))
    assert check(e-k0*j2)
    rawquad.append(k0)
assert any(v!=0 for v in rawquad)
f=Y**4/4-D(vv(A*base))
j3=t*(t-R)*Y*(Y-R)/4
rem=S.rem(f-j3,sig,Y)
coef=sn(rem.subs(Y,R)/j2.subs(Y,R))
assert check(rem-coef*j2)
print('literal four-row lower frame determinant:',S.factor(M.det()))
print('actual cubic span: Y(Y−rho)(Y−r); genuine clock prefix adds Y·sigma3')
print('actual nominal-zero cubic primitive contributes exactly J2, rank one')
print('actual pure cubic next primitive residue modulo the separate span: r(r−rho)Y(Y−rho)/4')
print('PASS: original actual old word and depth-four reduction identities')
