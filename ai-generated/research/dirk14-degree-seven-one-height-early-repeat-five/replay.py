"""Literal rank-four first-five one-height-label prefix and exact moving gate."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from sympy import Matrix, QQ, Poly, Rational as Q, cancel, invert, symbols

t,r,z,g=symbols("t r z g")
H=Q(1,6)
J=lambda p,x:Poly(p,t).integrate().as_expr().subs(t,x)
B=3*(r-1)*(r-2)
gr=r**3/(36*(r-1))
gamma=(r-Q(1,2))/B
omega_r=(r**3/3-r*r/2)/(r*(r-1))
omega_rep=Q(1,2)+H/(r-1)+gamma
T4_1=(r*r+r-Q(4,5))/gamma
w1=r*r/2-r*omega_r
T4_r=(w1+omega_r*r**4-r**5/5)/gr
R0_1=omega_rep+gr/(gamma*r*(r-1))
T=lambda x,v1,vr:cancel(v1+(vr-v1)*(x-1)/(r-1))
T4=T(z,T4_1,T4_r)
R0=T(z,R0_1,omega_r)
X=[0,1,r,z]
def ca(nodes):
    return [prod((t-v)/(x-v)for k,v in enumerate(nodes)if k!=i)
            for i,x in enumerate(nodes)]
def ex(p):
    f=Poly(p,t)
    return cancel(J(p,z)+B*g*f.nth(3))
_,W1,Wr,Wz=map(ex,ca(X))
Ag=Wr*gr+gamma*(g-H*W1)+Wz*g
f=Poly(cancel(Ag-g*R0),g)
C4=prod(t-x for x in X)
n=cancel(J(C4,z))
l=cancel(T4-B*(1+r+z))
a,b,c=[f.nth(k)for k in (2,1,0)]
D=r*r-4*r+1
U=r*r-3*r+1
E=5*r*r-14*r+5
Z=-r*(r+1)/D
G=-r**3*(r+1)**2*(2*r-1)*E/(36*(r-1)*D**4)
assert cancel(a*n*n-b*n*l+c*l*l-3*z**3*(z-r)*(r-1)*(z-1)*(D*z+r*(r+1))**2
              /(100*(r-2)*(2*r-1)**2))==0
assert cancel(l.subs(z,Z)-9*r*(r-1)*(r+1)*U/(5*(2*r-1)*D))==0
assert cancel(n.subs(z,Z)+l.subs(z,Z)*G)==0
assert cancel(f.as_expr().subs({z:Z,g:G},simultaneous=True))==0
assert cancel(Z-1+(r-1)*(2*r-1)/D)==0 and cancel(Z-r+r*(r-2)*(r-1)/D)==0
print("Two actual fifth checks give a guarded undivided square and the real scalar/mark solution on the separated branch.")

pu=Poly(U,r,domain=QQ)
def modU(f):
    n,d=cancel(f).as_numer_denom()
    assert Poly(d,r).gcd(pu).degree()==0
    return Poly(n*invert(d,U,r),r,domain=QQ).rem(pu).as_expr()
assert modU(n.subs(z,Z))==modU(l.subs(z,Z))==0
aa,bb,cc,gg=[modU(q.subs(z,Z))for q in (a,b,c,G)]
assert aa==Q(33,5)-Q(12,5)*r and gg==Q(5,36)-Q(5,12)*r
assert Poly(aa,r).gcd(pu).degree()==0
assert (Poly(bb+2*aa*gg,r).rem(pu)).is_zero and (Poly(cc-aa*gg**2,r).rem(pu)).is_zero
assert pu.discriminant()==5
print("At both real polar embeddings the original mark is a nonzero scalar times one real square; no spurious height solve.")

A=Matrix([[Q(u)for u in row.split()]for row in (
    "0 0 0 0 0","1/2 1/2 0 0 0","4/27 -1/108 7/36 0 0",
    "0 1/20 3/4 1/5 0","2 -2 -3 5 0",
)])
X=Matrix([Q(u)for u in ("0","1","1/3","1","2")])
V=lambda n:Matrix([u**n for u in X])
h=A*V(2)-V(3)/3
g=A*h-h/2
assert A*V(0)==X and A*X==V(2)/2
assert h==Matrix([0,Q(1,6),0,0,0])
assert g==Matrix([0,0,-Q(1,648),Q(1,120),-Q(1,3)])
assert all(A[i,j]==0 for i in range(5)for j in range(i+1,5))
assert all(A[j,k]!=0 for j,k in ((3,1),(3,3),(4,1),(4,3)))
assert Matrix.hstack(*[V(k)for k in range(8)],h,g,g.multiply_elementwise(X)).rank()==5
@cache
def parts(n,k=1):
    return [()] if not n else [(j,*s)for j in range(k,n+1)for s in parts(n-j,j)]
reads,fac,levels=[],[],[[]]
sp=[[]for _ in range(8)]
for n in range(1,8):
    levels.append([])
    for part in parts(n-1):
        for forest in product(*[combinations_with_replacement(levels[k],part.count(k))for k in sorted(set(part))]):
            cs=[i for f in forest for i in f]
            gamma=n*prod(fac[i]for i in cs)
            v=Matrix([prod(reads[i][j]for i in cs)for j in range(5)])
            err=v-Q(n,gamma)*V(n-1)
            assert err[0]==0
            for m in range(n,8):sp[m].append(err)
            levels[n].append(len(fac))
            fac.append(gamma)
            reads.append(A*v)
assert len(fac)==85
assert [Matrix.hstack(*sp[i]).rank()for i in range(3,8)]==[0,1,2,3,4]
p1=g.multiply_elementwise(X)
p2=g.multiply_elementwise(V(2))
assert Matrix.hstack(*sp[5],h,g).rank()==2
assert Matrix.hstack(*sp[6],h,g,p1).rank()==3
assert Matrix.hstack(*sp[7],h,g,p1,p2).rank()==4
print("Explicit rational five physical rows: real early repeated label has zero h but live g, true feature rank five, and all 85 original rooted grade ranks 0/1/2/3/4.")
