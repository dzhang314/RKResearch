#!/usr/bin/env python3
"""Exact number-field tableau and original rooted recursion for the rank-one first tap."""
from functools import lru_cache
from math import prod
import sympy as S
from sympy.polys.matrices import DomainMatrix
Q=S.Rational
X,z=S.symbols("X z")
raw_rows=[[],[Q(1,5)],[Q(3,40),Q(9,40)],[Q(44,45),Q(-56,15),Q(32,9)],
 [Q(19372,6561),Q(-25360,2187),Q(64448,6561),Q(-212,729)],
 [Q(9017,3168),Q(-355,33),Q(46732,5247),Q(49,176),Q(-5103,18656)],
 [Q(35,384),0,Q(500,1113),Q(125,192),Q(-2187,6784),Q(11,84)]]
A0=S.Matrix([r+[S.S(0)]*(7-len(r))for r in raw_rows])
D0=S.Matrix([
 [1,0,0,0,0,0,0],
 [-Q(1337,240),0,Q(8432,1113),-Q(27,8),-Q(2187,4240),Q(66,35),0],
 [Q(1409,160),0,-Q(6432,371),Q(287,16),-Q(19683,8480),-Q(143,35),-3],
 [-Q(2033,480),0,Q(1552,159),-Q(233,16),Q(24057,8480),Q(11,5),4]])
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
    if k==1:return [()]
    prior=[v for j in range(1,k)for v in trees(j)]
    def rec(i,r):
        if r==0:yield ()
        for j in range(i,len(prior)):
            t=prior[j];a=n(t)
            if a>r:break
            for tail in rec(j,r-a):yield (t,)+tail
    return list(rec(0,k-1))
@lru_cache(None)
def exact_profile(t):
    u=S.ones(7,1)
    for v in t:u=u.multiply_elementwise(n(v)*A0*exact_profile(v))
    return u
def h(t):return S.expand(X**(n(t)-1)-(S.Matrix([[1,X,X**2,X**3]])*D0*exact_profile(t))[0])
all4=[t for j in range(1,5)for t in trees(j)]
assert all(h(t)==0 for t in all4)
assert D0[0,:]==S.eye(7)[0,:] and sum([D0[i,:]for i in range(4)],S.zeros(1,7))==S.eye(7)[6,:]
assert sum([D0[i,:]/(i+1)for i in range(4)],S.zeros(1,7))==A0[6,:]
assert all(exact_profile(t)[6]==1 for j in range(1,7)for t in trees(j))
qpoly=X**2*(1-X)**2; K=X*(X-1)
qsym=[h(t)for t in trees(5)]
assert all(S.rem(v,S.Poly(K,X).as_expr(),X)==0 and S.integrate(v,(X,0,1))==0 for v in qsym)
assert S.Matrix([[S.Poly(v,X).nth(i)for i in range(5)]for v in qsym]).rank()==2
ls6=[h(t)for t in trees(6)if all(n(u)<=4 for u in t)]
assert all(S.rem(v,K,X)==0 for v in ls6)
assert S.Matrix([[S.Poly(v,X).nth(i)for i in range(6)]for v in qsym+ls6]).rank()==4
# R is an actual grade-six combination with zero old and nominal entries.
Pshort=[list(exact_profile(t))+[int(k+1==n(t))for k in range(6)]for j in range(1,7)for t in trees(j)if all(n(u)<=4 for u in t)]
Pall=[list(exact_profile(t))+[int(k+1==n(t))for k in range(6)]for j in range(1,7)for t in trees(j)]
assert S.Matrix(Pshort).rank()==S.Matrix(Pall).rank()==11



uu=Q(1,20)
polyA=S.Poly(uu*X**3+(-36*uu**2+37*uu-10)*X**2+
             (96*uu**3-72*uu**2+6)*X-48*uu**3+48*uu**2-12*uu,X)
assert polyA.is_irreducible
assert polyA.count_roots(Q(6139,10000),Q(6141,10000))==1
a0=S.CRootOf(polyA,1)
assert Q(6139,10000)<a0<Q(6141,10000)
F=S.QQ.algebraic_field(a0)
zero,one=F.zero,F.one
def c(k):return F.convert(k)
def ssum(xs):return sum(xs,zero)
def sprod(xs):return prod(xs,start=one)
def pv(roots):
    p=[one]
    for t in roots:
        v=[zero]*(len(p)+1)
        for i,bp in enumerate(p):v[i]-=t*bp;v[i+1]+=bp
        p=v
    return p
def I(p,j=0):return ssum(x/c(i+j+1)for i,x in enumerate(p))
a,u=F.from_sympy(a0),c(uu)
b=c(2)*u;d=c(Q(91,100));e=c(Q(1,2));g=c(Q(21,100))
mm=pv([zero,one,a,b,u,d,e,g])
f=I(mm,1)/I(mm)
T=[a,b,u,d,e,f,g];ns=[zero,one]+T
assert len(set(map(str,ns)))==9
assert all(x not in (zero,one)for x in T)
def card(ij):
    x=ns[ij];qq=ns[:ij]+ns[ij+1:]
    return I(pv(qq))/sprod(x-y for y in qq)
mass=list(map(card,range(9)));L=mass[2:]
assert all(x!=zero for x in mass)
assert all(ssum(x*y**i for x,y in zip(mass,ns))==one/c(i+1)for i in range(10))
ra,rb=c(Q(1,32)),c(Q(27,1000))
bw=[ra,rb,L[2]/c(2),L[0],L[1],L[3],L[4],L[5],L[6],-ra,-rb,L[2]/c(2)]
PH=[0,1,2,0,1,3,4,5,6,0,1,2]
tt=[T[i]for i in PH]
Qv=lambda x:x*x*(one-x)**2
Qd=lambda x:c(2)*x*(one-x)*(one-c(2)*x)
q=-Qv(b)*(b-a)/Qv(a)
ma,mb=Qv(a),Qv(b)+q*Qd(a)
assert ma!=zero and mb!=zero and q!=zero
R=[ma if i in (0,9)else (mb if i in (1,10)else zero)for i in range(12)]
zz=[-a*(a*a/c(3)-c(3)*u*a/c(2)+c(2)*u*u),-b**3/c(12)]
assert zz[0]*mb==zz[1]*ma and zz[0]!=zero
def N(j):
    x=T[j];return one/(x*(x-one)*sprod(x-y for i,y in enumerate(T)if i!=j))
Lg=[N(i)for i in range(7)]
chi=L[6]*g*(g*g/c(3)-(a+b)*g/c(2)+a*b)/(bw[11]*Lg[6]*(u-a)*(u-b))
assert chi!=zero
# Weighted literal B rows; the neutral pair already agrees on both rough masks.
H5=[[Qd(x)for x in tt],[x*Qd(x)+Qv(x)for x in tt]]
EE=[[x*(x-one)*x**j for x in tt]for j in range(7)]
den=H5[0][0]*H5[1][1]-H5[0][1]*H5[1][0]
coef=[(-Qv(u)*H5[1][1]+u*Qv(u)*H5[0][1])/den,
      (-u*Qv(u)*H5[0][0]+Qv(u)*H5[1][0])/den]
W=[[zero]*12 for i in range(12)]
W[1][0]=bw[1]*q
W[2][:2]=[bw[2]*x for x in coef]
V=[zero]*12
for k,j in enumerate((3,4,2,5,6,7,8)):V[j]=chi*Lg[k]
for i,j,x in ((0,9,a*(c(4)*u-a)/(c(2)*u)),(1,10,b)):
    value=bw[j]*x/bw[11];V[i]-=value;V[j]+=value
W[11]=[bw[11]*x for x in V]
for j in range(2):W[11][j]+=bw[11]*coef[j]
Loc=[(i,j)for i in range(3,11)for j in range(i)];Nvar=len(Loc)
eq=[];keys=[]
unit=lambda i:[c(int(i==j))for j in range(12)]
def use(h,x,rhs,key):
    eq.append([x[i]*h[j]for i,j in Loc]+[rhs-ssum(x[i]*h[j]*W[i][j]for i in range(12)for j in range(i))])
    keys.append(key)
for i in range(3,11):
    for k in range(2):
        h=H5[k]
        err=-Qv(tt[i])*tt[i]**k if i<9 else (q*h[0] if i==10 else zero)
        use(h,unit(i),bw[i]*err,("H5",i,k))
for j in range(3):
    for k in range(7):
        h=[c(int(i==k))for i in PH]
        use(h,[x**j for x in tt],ssum(w*x**(j+1)*v/c(j+1)for w,x,v in zip(bw,tt,h)),("pool",j,k))
for j in (0,1):
    for i in (0,1,9,10):
        use(unit(i),[x**j for x in tt],bw[i]*tt[i]**(j+1)/c(j+1),("rough pure",j,i))
for i,j in ((0,9),(1,10)):
    h=[x+y for x,y in zip(unit(i),unit(j))]
    use(h,[x*x for x in tt],zero,("d2 masks",i))
    use(h,[x**4 for x in tt],zero,("d4 masks",i))
for j in (3,4):
    for k,h in enumerate(H5):
        use(h,[x**j for x in tt],ssum(w*x**(j+1)*v/c(j+1)for w,x,v in zip(bw,tt,h)),("d3,d4 H5",j,k))
use(R,[x**3 for x in tt],zero,("d3 R",0))
rr=[zz[0] if i in (0,9) else (zz[1]if i in (1,10)else zero)for i in range(12)]
for k,h in zip((0,3,8),(EE[0],EE[3],R)):
    use(h,rr,zero,("actual rank-one mixed",k))
for j,h in enumerate(EE[:5]+[[x+y for x,y in zip(unit(0),unit(9))],[x+y for x,y in zip(unit(1),unit(10))]]):
    use(h,[x/y for x,y in zip(V,bw)],zero,("neutral difference B",j))
M=DomainMatrix(eq,(len(eq),Nvar+1),F)
Rref,Piv=M.rref(method="GJ")
assert Nvar not in Piv
Eref=Rref.to_list()
sol=[zero]*Nvar
for i in range(Nvar):
    if i not in Piv:sol[i]=c(Q((i%7)-3,100))
for k,i in enumerate(Piv):
    sol[i]=Eref[k][-1]-ssum(Eref[k][j]*sol[j]for j in range(Nvar)if j not in Piv)
assert all(ssum(x*y for x,y in zip(row[:-1],sol))==row[-1]for row in eq)
print("Exact number-field weighted row solve",len(Piv),"of",Nvar,"on",len(eq),"equations.")
for (i,j),z in zip(Loc,sol):W[i][j]=z
B=[[z/w for z in row]for row,w in zip(W,bw)]
assert all(B[11][j]-B[2][j]==V[j]for j in range(12))
assert any(ssum((B[9][j]-B[0][j])*h[j]for j in range(12))!=zero for h in EE[:4])
oldC=[c(z)for z in A0*S.ones(7,1)]
AA=[[zero]*19 for i in range(19)]
for i in range(7):
    for j in range(i):AA[i][j]=c(A0[i,j])
C=[one-x for x in tt]
DE=[[ssum(c(D0[k,j])*x**k for k in range(4))for j in range(7)]for x in C]
for i in range(12):
    for j in range(7):
        AA[i+7][j]=ssum(c(D0[k,j])*C[i]**(k+1)/c(k+1)for k in range(4))-ssum(B[i][k]*DE[k][j]for k in range(i))
    for j in range(i):AA[i+7][j+7]=B[i][j]
BB=[mass[1]]+[zero]*5+[mass[0]]+bw
assert all(ssum(AA[i][:i])==x for i,x in enumerate(oldC+C))
@lru_cache(None)
def weight(t):
    out=[one]*19
    for ch in t:
        V0=weight(ch);p0=c(n(ch))
        out=[out[i]*p0*ssum(AA[i][j]*V0[j]for j in range(i))for i in range(19)]
    return out
def err(t):return ssum(x*y for x,y in zip(BB,weight(t)))-one/c(n(t))
for j in range(1,10):
    assert all(err(t)==zero for t in trees(j))
    print("Original rooted order",j,len(trees(j)))
assert all(weight(t)[9]==weight(t)[18]for j in range(1,9)for t in trees(j))
assert any(weight(t)[9]!=weight(t)[18]for t in trees(9))
chain=()
for j in range(9):chain=(chain,)
out=err(chain)
assert out!=zero
print("All 486 rooted conditions through nine exactly in QQ[a]; the neutral rows differ on size nine.")
print("Original tenth chain defect (display only):",F.to_sympy(out).evalf(12))
