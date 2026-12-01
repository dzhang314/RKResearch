"""Exact earlier dirty-7 and quiet-8 candidate audit, including its true extra rank."""
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from itertools import combinations_with_replacement,product
from math import prod
from pathlib import Path
from runpy import run_path
from fractions import Fraction

from flint import arb,ctx,fmpq
from sympy import QQ, CRootOf, Matrix, Poly, Rational as Q, symbols, interpolate, cancel, resultant
from sympy.polys.matrices import DomainMatrix as DM

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    m=run_path(str(root/"dirk14-degree-seven-five-copy-dirty-old-bank/replay.py"))
c,h,r,z=symbols("c h r z_dirty")
oldx=m["cn"][:6]
oldh=m["hn"][:6]
A6=Matrix(m["raw"][:6])[:,:6]
d1=Matrix([x**3*v for x,v in zip(oldx,oldh)])
d2=Matrix([v*v for v in oldh])
c6=Matrix([x**6 for x in oldx])
delta=(A6*c6)[5]-Q(1,7)
aa,bb=-(A6*d1)[5]/delta,-(A6*d2)[5]/delta
assert (delta,aa,bb)==(Q(1,2688),Q(7,30),Q(-1,4))
high=[h*c**3+aa*c**6,h*h+bb*c**6]
idx=[0,1,2,3,5]
C5=prod(c-oldx[i]for i in idx)
J=lambda p:sum(a*c**(k[0]+1)/(k[0]+1)for k,a in Poly(p,c).terms())
D=[C5]
C=[J(C5)]
for q in (c-1,c*c-1):
    p=interpolate([(oldx[i],-oldh[i]*q.subs(c,oldx[i]))for i in idx],c)
    D.append(p+h*q)
    C.append(J(p))
for a,f in zip((aa,bb),high):
    q=(f.subs({c:1,h:oldh[4]})-f.subs({c:1,h:0}))/oldh[4]
    p=interpolate([(oldx[i],f.subs({c:oldx[i],h:oldh[i]})-oldh[i]*q)for i in idx],c)
    D.append(f-p-h*q)
    C.append(a*c**7/7-J(p))
V=[cancel(y/(c*c*(c-1)**2)) for y in C]
assert all(Poly(y,c).degree()<=3 for y in V)
M=Matrix([[Poly(p,c).nth(j)for p in V]for j in range(4)])
assert M.rank()==4
L3=-(90*c**3-170*c*c+96*c-15)/84
assert Poly((Matrix([D])*M.nullspace()[0])[0]-h*(h-L3),c,h).is_zero
xi,free=M.T.gauss_jordan_solve(Matrix([t.subs(h,L3)for t in D]))
assert not free
df=[10*(9*z-8)/7,15*(6*z-5)/14,3*(7*z-5)/7,-(11*z*z-36*z+15)/14]
F0=(c-1)*(2*c-1)*(4*c-3)*(4*c-1)
assert all(Poly(a-F0*b.subs(z,c),c).is_zero for a,b in zip(xi,df))
d0,d1,d2,d3=df
f2=d2-2*r*d1+r*r*d0
f3=d3-3*r*r*d1+2*r**3*d0
L=2*(d1*d1-d0*d2)
N=d1*d2-d0*d3
assert Poly(d0*(f3-2*r*f2)-d1*f2-(r*L-N),r,z).is_zero
assert Poly(L,z).gcd(Poly(N,z)).degree()==0
P=Poly(1089*z**3-3443*z*z+3630*z-1275,z)
disc=90*z**3-170*z*z+96*z-15
assert Poly(resultant(f2,f3,r)-Q(25,16807)*(9*z-8)*disc*P.as_expr(),z).is_zero
assert f2.subs(z,Q(8,9)).subs(r,Q(11,15))==0
assert Poly(f2.subs(z,Q(8,9)),r).degree()==1
assert f3.subs(z,Q(8,9)).subs(r,Q(11,15))!=0
assert P.gcd(Poly(disc,z)).degree()==0 and P.gcd(Poly(L,z)).degree()==0
assert P.is_irreducible
rootwindow=P.intervals(eps=Q(1,10**42))
assert len(rootwindow)==1 and rootwindow[0][1]==1
assert Q(".95354")<rootwindow[0][0][0]<rootwindow[0][0][1]<Q(".95355")
print("Exact five-column ingress: actual height lock, undivided degree-loss polar excluded, unique real nonpolar cubic candidate.")

gg=CRootOf(P.as_expr(),0)
K=QQ.algebraic_field(gg)
O,I=K.zero,K.one
put=lambda t:K.from_sympy(Q(t))
Z=K.from_sympy(gg)
def pa(p):
    return sum((put(a)*Z**i for (i,),a in Poly(p,z).terms()),O)
H=pa(L3.subs(c,z))
R=pa(N)/pa(L)
assert H!=O
X=list(map(put,oldx))+[Z,R]
he=list(map(put,oldh))+[H,O]
assert all(a!=b for i,a in enumerate(X)for j,b in enumerate(X[:i]) if (i,j)!=(5,4))
def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),O)
def mat(m):
    return DM(m,(len(m),len(m[0])),K)
def tr(m):
    return list(map(list,zip(*m)))
def solve(m,b):
    return [v[0] for v in mat(m).inv().matmul(mat([[a]for a in b])).to_list()]
A=[[put(t)for t in row]+[O,O] for row in A6.tolist()]
fm=lambda p,x,h:sum((put(t)*x**i*h**j for (i,j),t in Poly(p,m["s"],m["z"]).terms()),O)
low7=[[x**j for j in range(5)]+[h,h*x] for x,h in zip(X[:7],he[:7])]
A.append(solve(tr(low7),[fm(p,Z,H)for p in m["TS"][:5]+m["RS"][:2]])+[O])
G=[[x**j for j in range(6)]+[h*x**j for j in range(3)]for x,h in zip(X,he)]
piv=mat(G).rref()[1]
assert len(piv)==8
want=[R**(j+1)/(j+1)for j in range(6)]+[O]*3
A.append(solve(tr([[u[j]for j in piv]for u in G]),[want[j]for j in piv]))
assert A[7][6]!=O and [dot(A[7],u)for u in tr(G)]==want
assert all(A[i][j]==O for i in range(8) for j in range(i+1,8))
assert all(sum(row,O)==x for row,x in zip(A,X))
assert all(dot(row,[y*y for y in X])-x**3/3==h for row,x,h in zip(A,X,he))
d1=[h*x**3 for x,h in zip(X,he)]
d2=[h*h for h in he]
c6=[x**6 for x in X]
for d,a in zip((d1,d2),(aa,bb)):
    a=put(a)
    row=[b+a*w for b,w in zip(d,c6)]
    assert all(dot(A[i],row)==a*X[i]**7/7 for i in (5,7))
print("The unique real candidate gives genuine nonzero physical dirty tap and exact quiet eighth low reads and the two selected high outputs.")

@cache
def parts(n,k=1):
    return [()] if not n else [(j,*a)for j in range(k,n+1)for a in parts(n-j,j)]
levels=[[]]
reads=[]
gam=[]
F6,F7=[],[]
for n in range(1,8):
    levels.append([])
    for p in parts(n-1):
        for tt in product(*[combinations_with_replacement(levels[k],p.count(k))for k in sorted(set(p))]):
            tags=[i for t in tt for i in t]
            g=n*prod(gam[j]for j in tags)
            vv=[prod((reads[j][i]for j in tags),start=I) for i in range(8)]
            f=[u-n*x**(n-1)/g for x,u in zip(X,vv)]
            assert all(f[i]==O for i in (0,5,7))
            if n<=6:F6.append(f)
            F7.append(f)
            levels[n].append(len(gam))
            gam.append(g)
            reads.append([dot(r,vv)for r in A])
assert len(gam)==85 and mat(F6).rank()==3 and mat(F7).rank()==5
rho=[dot(row,c6)-x**7/7 for x,row in zip(X,A)]
f65=[dot(row,[x**5 for x in X])-t**6/6 for t,row in zip(X,A)]
assert F7[65]==f65
def det(f):
    a,b=[dot(A[i],f)for i in (5,7)]
    return a*rho[7]-b*rho[5]
assert all(det(f)==O for f in F7[:65])
assert det(f65)!=O and rho[5]==put(delta)
assert mat(F6+[d1,d2]).rank()==4 and mat(F6+[d1,d2,f65]).rank()==5
def bf(v):
    v=Fraction(str(v))
    return arb(fmpq(v.numerator,v.denominator))
ctx.prec=384
lb,ub=rootwindow[0][0]
rb=bf(lb).union(bf(ub))
w=bf(0)
for coef in det(f65).to_list():
    w=w*rb+bf(coef)
assert bf("-7.36e-11")<w<bf("-7.34e-11")
print("All 85 true old profiles have ranks F6/F7=3/5; the first extra rooted read A(c^5)−c^6/6 forces inherited rank two, not one.")
