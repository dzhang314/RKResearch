#!/usr/bin/env python3
"""Scaled old bank paying both real Jacobi print columns with genuine earlier-clean taps."""
import contextlib
from functools import lru_cache
from hashlib import sha256
import io
from math import prod
from pathlib import Path
from runpy import run_path

import sympy as S
from flint import arb, ctx

ctx.dps=230
pred=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap"
assert sha256((pred/"SHA256SUMS").read_bytes()).hexdigest()==(
 "3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6")
assert sha256((pred/"replay.py").read_bytes()).hexdigest()==(
 "6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8")
with contextlib.redirect_stdout(io.StringIO()):
    m=run_path(str(pred/"replay.py"))
t,c,h,g,old,pd,p6,donors,P,tap = [
    m[y] for y in ("t","c","h","g","old","pd","p6","donors","P","tap")]
u,a,X=S.symbols("u a X")
Q=S.Rational
X0,X2=Q(1,8),Q(1,2)
Df=donors.col_join(S.Matrix([old["col_values"](t,0,0)]))
Di=Df.inv()
F=[p6,pd]
inp=[S.Matrix([x**6 for x in c+[t]]),S.Matrix([x**3*y for x,y in zip(c,h)]+[0])]
pl=[sum(z*u**i for i,z in enumerate((Di*v)[:6]))for v in inp]
eps=[S.factor(u**6-pl[0]),S.factor(-pl[1])]
def det2(v,w):return v[0]*w[1]-v[1]*w[0]
J=S.Poly(S.jacobi(6,1,1,2*a-1),a).primitive()[1].as_expr()
jj=S.Poly(J,a)
shape=S.Poly((X-1)*J.subs(a,X),X)
assert [sum(k/(j+i+1) for (i,),k in shape.terms())for j in range(7)]==[
    Q(-1,56)]+[0]*6
K=t*J.subs(a,1-(1-a)*t)
num,den=S.fraction(S.cancel(det2([e.subs(u,X0)for e in eps],
                  [v.subs(t,X0)*K-v*K.subs(t,X0)for v in F])))
def ball(v):
    v=Q(v)
    return arb(int(v.p))/int(v.q)
def nz(z):
    assert 0 not in z
    return z
Z,O=arb(0),arb(1)
def hull(l,r):
    return ball((l+r)/2)+arb(0,ball((r-l)/2).upper())
def make(f,g):
    return [[(ij,ball(a))for ij,a in S.Poly(q,*g).terms()]for q in f]
def polyval(p,*zz):
    return sum(c*prod(z**j for z,j in zip(zz,k))for k,c in p)
A0,A1=map(Q,[".204149909283428848",".204149909283428850"])
assert jj.count_roots(A0,A1)==1 and len(jj.intervals())==6
assert jj.eval(A0)*jj.eval(A1)<0
lo,hi=A0,A1
sgn=1 if jj.eval(lo)>0 else -1
for _ in range(420):
    mid=(lo+hi)/2
    z=jj.eval(mid)*sgn
    assert z
    if z>0:lo=mid
    else:hi=mid
aa=hull(lo,hi)
lam=O-aa
assert ball(".7958")<lam<ball(".7959")
[q,qd,dn]=make([num,S.diff(num,t),den],(a,t))
v0,v1=map(Q,["1.17332740","1.17332742"])
fl,fr=polyval(q,aa,ball(v0)),polyval(q,aa,ball(v1))
assert fl*fr<0
sgn=1 if fl>0 else -1
nz(polyval(qd,aa,hull(v0,v1)))
lo,hi=v0,v1
for _ in range(326):
    mid=(lo+hi)/2
    z=polyval(q,aa,ball(mid))*sgn
    assert 0 not in z
    if z>0:lo=mid
    else:hi=mid
v=hull(lo,hi)
nz(polyval(dn,aa,v))
assert 0 in polyval(q,aa,v)
print("The specified genuine second old contact has a unique real root in its strictly guarded box.")

def val(f,z):
    n,d=S.fraction(S.cancel(f))
    q,r=make([n,d],(t,))
    return polyval(q,z)/nz(polyval(r,z))
def read_eps(uu,tt):
    return [val(e.subs(u,uu),tt) if isinstance(uu,S.Basic) else poly_eps(e,uu,tt) for e in eps]
def poly_eps(e,uu,tt):
    n,d = S.fraction(e)
    q,r = make([n,d],(u,t))
    return polyval(q,uu,tt)/nz(polyval(r,uu,tt))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def solve(M,rhs):
    n=len(rhs)
    A=[list(a)+[b]for a,b in zip(M,rhs)]
    for j in range(n):
        k=max(range(j,n), key=lambda i:abs(A[i][j]).lower())
        A[j],A[k]=A[k],A[j]
        p=nz(A[j][j])
        for h0 in range(j+1,n+1):
            A[j][h0]/=p
        for k in range(n):
            if j!=k:
                r=A[k][j]
                for h0 in range(j+1,n+1):
                    A[k][h0]-=r*A[j][h0]
    return [a[-1]for a in A]
[jac]=make([J],(a,))
Kval=lambda y:y*polyval(jac,O-lam*y)
X0b,X2b=ball(X0),ball(X2)
gain=[val(f,X0b)/nz(Kval(X0b)) for f in F]
assert all(0 not in x for x in gain)
goal=lambda y:[g*Kval(y)for g in gain]
res=lambda y:[a-val(f,y)for a,f in zip(goal(y),F)]
e1=read_eps(X0,v)
r1=res(v)
m1=r1[1]/nz(e1[1])
assert 0 in m1*e1[0]-r1[0] and abs(m1).lower()>ball("1e-8")
e2a,e2b=read_eps(X0,X2b),read_eps(v,X2b)
di=det2(e2a,e2b)
assert abs(di).lower()>ball("2e-6")
m2=solve(list(zip(e2a,e2b)),res(X2b))
assert all(0 not in x for x in m2)
print("The second old row uses a nonzero earlier-clean tap and the third uses a live true two-direction old solve.")

def features(xb,hh,gg):
    return [xb**j for j in range(6)]+[hh,xb*hh,xb**2*hh,gg]
def clean(cc,prev,mm):
    # Compensate every new donor by its actual native feature vector.
    rhs=[cc**(j+1)/(j+1) for j in range(6)]+[Z]*4
    for p,w in zip(prev,mm):
        rhs=[a-w*b for a,b in zip(rhs,features(p,Z,Z))]
    L=[features(ball(x),ball(y),ball(z))for x,y,z in zip(c,h,g)]+[features(cc,Z,Z)]
    s=solve(list(zip(*L)),rhs)
    return s[:-1]+list(mm)+s[-1:]
rs=[[ball(x)for x in p]for p in m["A"]]
rs += [clean(X0b,[],[]),clean(v,[X0b],[m1]),clean(X2b,[X0b,v],m2)]
cc=[lam*ball(x)for x in c]+[lam*x for x in (X0b,v,X2b)]
rows=[[lam*x for x in r]for r in rs]
assert len(rows)==12 and all(len(r)==i+1 for i,r in enumerate(rows))
assert all(0 in sum(r)-x for r,x in zip(rows,cc))
assert min(abs(x-y).lower()for k,x in enumerate(cc) for y in cc[:k])>ball(".019")
assert all(x<1 for x in cc)
Fcols=[[x**k for x in cc]for k in range(8)]
hh=[lam**3*ball(x)for x in h]+[Z]*3
gg=[lam**5*ball(x)for x in g]+[Z]*3
Fcols += [[x**k*h for x,h in zip(cc,hh)]for k in range(3)]+[gg]
M=list(zip(*Fcols))
d=[x**3*h for x,h in zip(cc,hh)]
cd=[x*y for x,y in zip(cc,d)]
dp=solve(M,d)
assert abs(dp[7]).lower()>ball("1e-5")
for i in range(6):
    assert all(0 in dot(rows[k],Fcols[i])-cc[k]**(i+1)/(i+1) for k in (0,7,9,10,11))
for i in range(8,12):
    assert all(0 in dot(rows[k],Fcols[i]) for k in (0,7,9,10,11))
act=lambda v:[dot(r,v)for r in rows]
meas=(0,7,9,10,11)
rho=[a-b/7 for a,b in zip(act(Fcols[6]),Fcols[7])]
adj=act(d)
for i, p in enumerate((rho,adj)):
    for k in meas:
        assert 0 in p[k]-lam**7*gain[i]*(cc[k]/lam)*polyval(jac,O-cc[k])
eta=gain[1]/nz(gain[0])
assert 0 not in eta+ball(Q(14,69))
# R=u_d-eta*rho is independently outside d,cd modulo actual F6.
R=[a-eta*b for a,b in zip(adj,rho)]
basis=Fcols[8:]+[d,cd,R]
ind=m["S"].Matrix(list(zip(*(m["F"]+m["pad"][:2]+[m["rho"]]))))
ii=ind.T.rref()[1]
assert len(ii)==7
solve([[v[i]for v in basis]for i in ii],[Z]*7)
@lru_cache(None)
def phi(tr):
    if not tr:return (O,)*12
    return tuple(prod(a,start=O)for a in zip(*(act(phi(u))for u in tr)))
count=0
for n in range(1,9):
    for tr in old["trees"](n):
       out=phi(tr)
       for k in (meas if n<=7 else meas[:2]):
           q=out[k]-cc[k]**(n-1)*ball(Q(n,old["den"](tr)))
           assert 0 in q and abs(q).upper()<ball("1e-85")
       count+=1
assert count==200
print("Twelve causal old rows, full degree-seven decoder, independent physical marked difference, and all 200 original old profiles replayed.")
print("Both actual measured size-eight prints are nonzero multiples of (X-1) J6 with all six exact positive-power moments.")
