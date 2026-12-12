#!/usr/bin/env python3
import sympy as S,flint as F
x,u,t,z,lam=S.symbols("x u t z lam")
p=2*t;r=t*z
M=z**3*(3*z*z-15*z+20)/16
BJ=S.Matrix(5,5,lambda i,j:S.factorial(i+1)*S.factorial(j+1)/S.factorial(i+j+4))
d=S.Matrix([[r**j-M*p**j for j in range(1,6)]])*BJ.inv()
mu=[S.expand((d*S.Matrix([S.factorial(i+1)*S.factorial(j)/S.factorial(i+j+2)for i in range(5)]))[0])for j in range(7)]
psi0=S.expand(sum(d))
R=u*u*(2-u)-4*(u-1)*(u-z)/(2-z)+lam*(u-1)*(u-2)*(u-z)
P2=(u-2)*(u-z)
def integ(P):
    poly=S.Poly(S.expand(P),u)
    return S.factor(S.cancel(sum(mj*mu[i]/t**i for (i,),mj in poly.terms())))
g0=integ(R*P2)-R.subs(u,0)*2*z*psi0/42
g1=integ(u*R*P2)
L=S.factor(S.cancel(g0.diff(lam)*g1.subs(lam,0)-g1.diff(lam)*g0.subs(lam,0)))

def J(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
E=S.Poly(S.expand(16*J(t*z)-16*M*J(2*t)),z).exquo(S.Poly(z-2,z)).as_expr()
Ln,Ld=S.fraction(L)
assert all(S.Poly(a,t,z).degree_list() in [(1,0),(0,1)] for a,m in S.factor_list(Ld)[1])
assert all(S.factor(a) in [t,z,z-1,z-2] for a,m in S.factor_list(Ld)[1])
Qp=S.Poly(Ln,t,z).exquo(S.Poly(z**4*(z-2),t,z)).as_expr()
C=F.fmpz_mpoly_ctx.get(["t","z"])
def f(u0):
    p=S.Poly(u0,t,z).clear_denoms()[1].primitive()[1]
    return C.from_dict({k:int(v) for k,v in p.terms()})
ee,gg=map(f,[E,Qp])
res=ee.resultant(gg,"z");rv=res.to_dict()
ff=F.fmpz_poly([rv.get((j,0),0) for j in range(res.degrees()[0]+1)])
T43=[a for a,m in ff.factor()[1] if a.degree()==43][0]
def md(A,tv,p):
    d={}
    for (a,b),w in A.to_dict().items():
        d[b]=(d.get(b,0)+int(w)*pow(tv,a,p))%p
    return F.fmpz_mod_poly_ctx(p)([d.get(j,0)for j in range(max(d)+1)])

assert ff.degree()==48 and sorted((a.degree(),m)for a,m in ff.factor()[1])==[(1,5),(43,1)]
assert not(ff % F.fmpz_poly([0,1])**5)
print("exact two raw moments leave one irreducible degree-43 t factor")
pp,tv,zv=23,21,21
ctx=F.fmpz_mod_poly_ctx(pp)
pol=ctx([int(v)%pp for v in T43])
assert pol.degree()==43 and not pol(tv) and pol.derivative()(tv)
a,b=md(ee,tv,pp),md(gg,tv,pp)
assert a.degree()==4 and b.degree()==8 and a.gcd(b)==ctx([-zv,1])
def modu(w):
    return int(w.p)*pow(int(w.q),-1,pp)%pp
def eval0(w):
    return modu(S.cancel(w.subs({t:tv,z:zv})))
g11,g10=eval0(g1.diff(lam)),eval0(g1.subs(lam,0))
g01,g00=eval0(g0.diff(lam)),eval0(g0.subs(lam,0))
assert g11 or g01
lv=(-g10*pow(g11,-1,pp) if g11 else -g00*pow(g01,-1,pp))%pp
assert lv==17 and not ((g01*lv+g00)%pp or (g11*lv+g10)%pp)
X=ctx([0,1]);O=ctx([1])
def inv(a):return pow(int(a)%pp,-1,pp)
moments=[eval0((mu[j+3]-(z+2)*t*mu[j+2]+2*z*t*t*mu[j+1])/t**(j+3))for j in range(4)]
m0,m1,m2,m3=moments
de=(m0*m2-m1*m1)%pp
assert de
b0=(m1*m2-m0*m3)*inv(de)%pp; c0=(m1*m3-m2*m2)*inv(de)%pp
hull=X*X+b0*X+c0
assert hull==X*X+5*X+16
R0=X*X*(2-X)-4*(X-1)*(X-zv)*inv(2-zv)+lv*(X-1)*(X-2)*(X-zv)
def J0(x):return 132*(tv*x)**5-330*(tv*x)**4+300*(tv*x)**3-120*(tv*x)**2+20*tv*x-1
fun=zv*zv*(2-zv);k=zv*zv*(zv-1)*(3*zv-7)*inv(3)%pp
V0=[1,2,zv]
S0=-3*J0(2)*inv(4)%pp
assert S0
MS=[J0(1)%pp,-J0(2)*inv(4)%pp,(J0(zv)-S0*k)*inv(fun)%pp]
m0=ctx([])
for a,b in zip(V0,MS):
    p0=O
    for aa in V0:
        if aa!=a:p0*=(X-aa)*inv(a-aa)
    m0+=b*p0
W=(15*(X-zv)*(X-2)*(R0-X*X*(2-X))-(3*X*X+3*X-14)*R0-X**3*(3*X*X-15*X+20))*inv(12)
test=J0(X)-R0*m0-S0*W
assert hull.gcd(test).degree()==0
print("simple good place modulo 23 fixes t,z,lambda=21,21,17; the actual raw hull and marker are coprime")
