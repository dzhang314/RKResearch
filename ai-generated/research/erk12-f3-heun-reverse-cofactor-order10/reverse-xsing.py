#!/usr/bin/env python3
"""Scratch: reverse fourth-row geometry with the literal x=15/43 branch."""
import sympy as S
from sympy.polys.matrices import DomainMatrix
from functools import lru_cache
from itertools import combinations
from math import prod
F=S.Rational
y,z,r,q,j=S.symbols("y z r q j")
a,b,x=F(19,35),F(1,5),F(15,43)
K=lambda t:t*(t-1)
J=lambda t:-(1-t)**2*(2*t+1)/6
Jt=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
JJ=lambda t:-(1-t)**3*(1+t)/12
J4=lambda t:66*t**4-132*t**3+84*t**2-18*t+1
J5=lambda t:(2*t-1)*J4(t)/132
DN=S.Matrix([[K(a),K(b)],[a*K(a),b*K(b)]])
DNinv=DN.inv()
tb,tx=J(b)/K(a),DNinv*S.Matrix([J(x),Jt(x)])
Uy0=(DNinv*S.Matrix([J(y),Jt(y)]))[1]*J(b)-JJ(y)
assert S.cancel((DNinv*S.Matrix([K(x),x*K(x)]))[1]*J(b)-J(x))==0
Ub,Ux=-JJ(b),tx[1]*J(b)-JJ(x)
L=lambda y,vb,vx:vb+(y-b)*(vx-vb)/(x-b)
p=S.Poly(S.cancel(Uy0*(y-r)-J5(y)*L(y,Ub*(b-r)/J5(b),Ux*(x-r)/J5(x))),r)
assert p.degree()==1
Rc=S.factor(-p.nth(0)/p.nth(1))
print('literal singular prefix contact shape r(y), degrees',[(S.degree(v,y))for v in Rc.as_numer_denom()],flush=True)
W=lambda t:S.cancel(J5(t)/(t-Rc))
Uz=S.cancel(W(z)*L(z,Ub/W(b),Ux/W(x)))
T0=[a,b,x,y]
B0=S.zeros(4)
B0[1,0]=tb;B0[2,:2]=tx.T;B0[3,2]=q
B0[3,:2]=(DNinv*S.Matrix([J(y)-q*K(x),Jt(y)-q*x*K(x)])).T
xn=S.symbols('xn')
D=S.Matrix([[1-xn,3*xn*(1-xn),3*xn**2-2*xn]])
Dint=D.applyfunc(lambda t:S.integrate(t,(xn,0,xn)))
DD=S.Matrix([list(D.subs(xn,1-z0))for z0 in T0])
II=S.Matrix([list(Dint.subs(xn,1-z0))for z0 in T0])
A=S.zeros(7)
A[:3,:3]=S.Matrix([[0]*3,[1,0,0],[F(1,2),F(1,2),0]])
A[3:,:3]=(II-B0*DD).applyfunc(S.cancel);A[3:,3:]=B0
A0=A.tolist()
Kf=S.QQ.frac_field(y,z)
cv=lambda v:Kf.from_sympy(S.sympify(v))
one,zero=Kf.one,Kf.zero
Pf=lambda v:S.Poly.from_dict({(i,):cv(c)for (i,),c in S.Poly(v,q).terms()},q,domain=Kf)
M0=[[Pf(v)for v in row]for row in A0]
oneP=Pf(1);zeroP=Pf(0)
def dot(x,y):return sum((a*b for a,b in zip(x,y)),zeroP)
@lru_cache(None)
def n(t):return 1+sum(n(s)for s in t)
@lru_cache(None)
def trees(k):
    if k==1:return ((),)
    prior=[v for j in range(1,k)for v in trees(j)]
    def rec(i,r):
        if r==0:yield ();return
        for j in range(i,len(prior)):
            t=prior[j];ad=n(t)
            if ad>r:break
            for tail in rec(j,r-ad):yield (t,)+tail
    return tuple(rec(0,k-1))
@lru_cache(None)
def stage(t):
    V=[oneP]*7
    for s in t:
        w=stage(s)
        V=[(p*dot(row[:i],w[:i])).mul_ground(cv(n(s)))for i,(p,row) in enumerate(zip(V,M0))]
    return V
for k in range(1,6):
    for t in trees(k):
        assert all(v.degree()<=0 for v in stage(t))
# Solve the actual fourth-row pure constraints, holding the x tap free.
Lcols=[[K(t)for t in T0],[K(t)*t for t in T0],[0,J(b),J(x),J(y)]]
fit=[0,1,3]
MT=DomainMatrix([[cv(row[k])for k in fit]for row in Lcols],(3,3),Kf)
assert MT.det()!=zero
rhs=DomainMatrix([[cv(v)]for v in [J(z),Jt(z),JJ(z)+Uz]],(3,1),Kf)
slope=DomainMatrix([[-cv(row[2])]for row in Lcols],(3,1),Kf)
bf=[w[0]for w in MT.inv().matmul(rhs).to_list()]
bs=[w[0]for w in MT.inv().matmul(slope).to_list()]
G=[]
for t in trees(5):
    v=stage(t)
    ee=[dot(M0[i],v)-Pf((1-T0[i-3])**5/5)for i in range(4,7)]
    weights=[cv(S.cancel(W(z)/W(tt)*prod((z-u)/(tt-u)for u in [b,x,y]if u!=tt)))for tt in [b,x,y]]
    target=sum((e.mul_ground(w)for e,w in zip(ee,weights)),zeroP)
    comp=[v[i]-dot([Pf(d)for d in DD.row(i-3)],v[:3])for i in range(3,7)]
    assert all(c.degree()<=0 for c in comp)
    r0=target+Pf((1-z)**5/5)-dot([Pf(d)for d in Dint.subs(xn,1-z)],v[:3])
    z0=r0-sum((comp[k].mul_ground(w)for k,w in zip(fit,bf)),zeroP)
    z1=comp[2]+sum((comp[k].mul_ground(w)for k,w in zip(fit,bs)),zeroP)
    assert z0.degree()<=1 and z1.degree()<=0
    G.append([z1.rep.nth(0),-z0.rep.nth(1),-z0.rep.nth(0)])
assert DomainMatrix([r[:2]for r in G],(9,2),Kf).rank()==1
print('Fourth true affine coefficient rank one.',flush=True)
for i,row in enumerate(G):
    print('active affine columns',i,[u!=zero for u in row[:2]],flush=True)
piv=next(i for i,g in enumerate(G)if g[0]!=zero)
a0,a1,rhs=G[piv]
rel=S.factor(Kf.to_sympy(a1/a0))
print('exact proportionality',rel,flush=True)
assert all(a0*row[1]==a1*row[0]for row in G)
m=[]
for i in range(9):
    if i==piv:continue
    v=a0*G[i][2]-rhs*G[i][0]
    if v==zero:continue
    pp=S.factor(Kf.to_sympy(v))
    print('Residual',i,'factor degrees',[(S.degree(f,y),S.degree(f,z),k)for f,k in S.factor_list(pp.as_numer_denom()[0],y,z)[1]],flush=True)
    m.append((i,pp))
print('Common num factor',S.factor(S.gcd_list([p.as_numer_denom()[0]for _,p in m])),flush=True)

fac=(y-z)*(5*z-1)*(43*z-15)
ri={i:S.Poly(S.cancel(p.as_numer_denom()[0]/fac),z,y,domain=S.QQ).primitive()[1].as_expr()for i,p in m}
G0=[]
for i,j in [(3,8),(5,8),(6,8),(2,8),(7,8)]:
    out=S.factor(S.resultant(ri[i],ri[j],z))
    ps=S.factor_list(out,y)[1]
    print("Resultant",i,j,[(S.degree(f,y),k)for f,k in ps],flush=True)
    if out!=0:
        G0.append(out)
print("Full projected y factors",[(str(f),k)for f,k in S.factor_list(S.gcd_list(G0),y)[1]],flush=True)
factors=S.factor_list(S.gcd_list(G0),y)[1]
def qdegree(p):return S.Poly(p,y).degree()
realCs=[]
for f,k in factors:
    ff=S.Poly(f,y,domain=S.QQ).monic()
    af=S.QQ.algebraic_field((ff,y))
    qy=af.unit
    def ay(p):
        a=af.zero
        for d in S.Poly(p,y).all_coeffs():a=a*qy+af.convert(d)
        return a
    def pz(p):
        return S.Poly.from_dict({I:ay(q)for I,q in S.Poly(p,z).terms()},z,domain=af)
    def evz(p,zz):
        a=af.zero
        for v in pz(p).rep.to_list():a=a*zz+v
        return a
    def value(p,zz):
        N,D=S.cancel(p).as_numer_denom()
        dd=evz(D,zz)
        return None if dd==af.zero else evz(N,zz)/dd
    p0=pz(ri[3])
    for i in sorted(ri):
        p0=p0.gcd(pz(ri[i]))
    p0=p0.monic()
    print("Fibre y degree",ff.degree(),"z gcd",p0.degree(),"# y reals",ff.count_roots(-S.oo,S.oo),flush=True)
    if p0.degree()!=1:
        print('gcd z',p0.as_expr(),flush=True) if p0.degree()>1 else None
        continue
    zz=-p0.rep.nth(0)
    tests={
      "contact numerator":p.nth(1),
      "y vs a":y-a,"z vs a":z-a,"y vs x":y-x,"z vs x":z-x,
      "b distinct y":y-b,"b distinct z":z-b,"y-z":y-z,
      "y scalar endpoint":y*(1-y),"z scalar endpoint":z*(1-z),"b-r":b-Rc,
      "x-r":x-Rc,"y-r":y-Rc,"z-r":z-Rc,
      "y Jacobi":J5(y),"z Jacobi":J5(z),"r not Jacobi":J5(Rc),
      "coefficient pivot":Kf.to_sympy(a0)
    }
    vals={n:value(v,zz)for n,v in tests.items()}
    bad=[n for n,v in vals.items()if v in (None,af.zero)]
    print("Physical bad guards",bad,flush=True)
    if bad:continue
    zzp=af.to_sympy(zz)
    for (yl,yh),_ in ff.intervals(eps=F(1,10**10)):
        v0=S.N((yl+yh)/2,17)
        print("candidate y,z,r ≈",v0,S.N(zzp.subs(y,v0),14),S.N(Rc.subs(y,v0),14),flush=True)
    realCs.append((ff.degree(),p0.degree()))
print("Possible physical prefixes",realCs,flush=True)
