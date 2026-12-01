"""Bind the true scalar embedding into a single exact degree-eighteen real field."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from json import loads
from hashlib import sha256
from itertools import product
import sympy as sy
import horizon
import ingress as quad
P=quad.P
RDIR=quad.RDIR
N,norm,h0,sg0=horizon.gate()
lo=sy.Rational(19290,13397);hi=sy.Rational(11483,7975)
assert horizon.sign(N.eval(lo))*horizon.sign(N.eval(hi))<0
fs=norm.factor_list()[1]
assert [(f.degree(),e)for f,e in fs]==[(2,2),(18,1)]
f18=fs[1][0]
assert f18.count_roots(lo,hi)==1 and fs[0][0].count_roots(lo,hi)==0
ridx=int(f18.count_roots(-sy.oo,lo))
TT=sy.CRootOf(f18.as_expr(),ridx)
K=sy.QQ.algebraic_field(TT)
assert K.mod.degree()==18
AZ,AO=K.zero,K.one
tt=K.from_sympy(TT)
def cast(q):
    q=Q(str(q))
    return K(sy.QQ(q.numerator,q.denominator))
def qc(p0,x):
    s=AZ
    for a in reversed(p0):
        s=s*x+a
    return s
p0=[];p1=[]
for i in range(N.degree()+1):
    u=[cast(t) for t in quad.K.from_sympy(N.nth(i)).to_list()]
    u=[AZ]*(2-len(u))+u
    p0.append(u[-1]);p1.append(u[-2])
dd=qc(p1,tt)
assert dd!=AZ
Rad=-qc(p0,tt)/dd
assert Rad*Rad==cast(quad.Gm.discriminant())
assert qc(p0,tt)+Rad*dd==AZ
print('exact real degree-eighteen theta; unique guarded root in the rational bracket, prescribed scalar quadratic embedding',flush=True)

def lift(q):
    return qc([cast(t)for t in reversed(q.to_list())],Rad)
def many(L):return list(map(lift,L))
def rect(M):return [many(L)for L in M]
def qdot(a,b):return sum((v*w for v,w in zip(a,b)),AZ)
def E(a,x):return qc(a,x)
def J(a):return [AZ]+[q/(j+1)for j,q in enumerate(a)]
def extend(a,n):return list(a)+[AZ]*(n-len(a))
def plus(a,b,c=AO):
    n=max(len(a),len(b))
    return [x+c*y for x,y in zip(extend(a,n),extend(b,n),strict=True)]
def mul(a,b):
    c=[AZ]*(len(a)+len(b)-1)
    for j,u in enumerate(a):
        for k,v in enumerate(b):c[j+k]+=u*v
    return c
def nod(xs):
    z=[AO]
    for x in xs:z=mul(z,[-x,AO])
    return z
def vec(x,j,n):
    z=[AZ]*n
    for a,b in zip(x,j,strict=True):z[b]+=a
    return z
def pivots(A,B=None):
    R=[list(r)+([] if B is None else [B[i]])for i,r in enumerate(A)]
    n=len(A[0]);i=0;ids=[]
    for j in range(n):
        k=next((k for k in range(i,len(R))if R[k][j]!=AZ),None)
        if k is None:continue
        R[i],R[k]=R[k],R[i]; pivot=R[i][j]
        R[i]=[x/pivot for x in R[i]]
        for k in range(len(R)):
            if k!=i and R[k][j]!=AZ:R[k]=plus(R[k],R[i],-R[k][j])
        ids.append(j);i+=1
        if i==len(R):break
    return ids,R
def lin(M,b):
    ids,R=pivots(M,b)
    assert all(r[-1]==AZ for r in R[len(ids):]),len(ids)
    a=[AZ]*len(M[0])
    for j,r in zip(ids,R):a[j]=r[-1]
    assert all(qdot(row,a)==x for row,x in zip(M,b,strict=True))
    return len(ids),a
def arank(A):return len(pivots(A)[0]) if A else 0
def fr(vec):
    a=[]
    for row in vec:
        if arank(a+[row])>len(a):a.append(row)
    return a
def intq(x):return int(x)
file=RDIR/'erk11-fourteen-joint-positive-shifts'/'opening.json'
assert sha256(file.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
O=loads(file.read_text())
def rf(q):
    a,b=[qc([cast(x)for x in L],tt)for L in q]
    assert b!=AZ
    return a/b
assert tt!=AZ and tt!=2*AO
v=tt*(12*tt**2-45*tt+40)/(15*(tt-2)**2)
assert v not in [AZ,2*AO]
assert all(rf(f)!=AZ for f in O['pivots'])
F=[[rf(v)/tt for v in row]for row in O['A']]
DF=[[rf(v)*tt**j for v in row]for j,row in enumerate(O['Pi'])]
assert [L[0]for L in zip(*DF)]==vec([AO],[0],8)
assert [sum(L,AZ)for L in zip(*DF)]==vec([AO],[7],8)
assert [E(J(L),AO)for L in zip(*DF)]==F[-1]+[AZ]
@lru_cache(None)
def Pf(t):return [prod(v)for v in zip(*(Flow(u)for u in t),strict=True)] if t else [AO]*8
@lru_cache(None)
def Flow(t):return [qdot(row,Pf(t))for row in F]
def rho(t):
    n=P['size'](t)
    x=[-qdot(row,Pf(t))for row in DF]+[AZ]*6
    x[n-1]+=cast(Q(n,P['fac'](t)));return x
assert all(not any(rho(t))for j in range(1,6)for t in P['levels'][j])
early=[rho(t)for t in P['levels'][6]]
prime=[rho(t)for t in P['levels'][7] if all(P['size'](s)<=5 for s in t)]
HH=fr(early)
assert len(HH)==3 and arank(early+prime)==5
assert all(a[0]==AZ and sum(a,AZ)==AZ for a in early+prime)
assert arank(HH+[extend(many(h0),len(HH[0]))])==3
print('literal F8 pivots and actual forward ranks 3/5 in the isolated theta field; exact compatible h0 in the true H',flush=True)
YY=many(quad.YY)
raw_w=quad.scalar_rule()
def scalar_rule():return many(raw_w)
cache0=quad.ingress()
def ingress():
    L,D,U,V,mu,mp,mt,kr,zp,zt,w,y,ids=cache0
    nw={k:(many(a),many(b))for k,(a,b)in U.items()}
    nV={k:many(a)for k,a in V.items()}
    assert all(not any(plus(q,[qdot(row,x)for row in rect(D)],-AO))for k,(x,q)in nw.items()if len(k)<=3)
    Vb=fr(nV.values())
    zp1,zt1,y1=many(zp),many(zt),many(y)
    assert arank([[E(vv,y1[i])-zp1[i]*E(vv,y1[0])-zt1[i]*E(vv,y1[1])for vv in Vb]for i in (3,4,5)])==3
    assert arank([[E(hh,1-y1[i])for i in (5,6,7)]for hh in HH])==3
    print('actual independent first-three donors and last-three H reads, certifying precisely one scalar compatibility',flush=True)
    return rect(L),rect(D),nw,nV,many(mu),many(mp),many(mt),lift(kr),zp1,zt1,many(w),y1,ids
@lru_cache(None)
def attach(t):
    u={tuple(sorted(t+((),)))}
    for j,s in enumerate(t):u.update(tuple(sorted(t[:j]+(v,)+t[j+1:]))for v in attach(s))
    return frozenset(u)
def name(t):return '['+''.join(map(name,t))+']'
def replay(A,b):
    @lru_cache(None)
    def ph(t):return [AO]*20 if not t else [prod(v)for v in zip(*(flo(s)for s in t),strict=True)]
    @lru_cache(None)
    def flo(t):return [qdot(row,ph(t))for row in A]
    T=[()];N=0
    for s in range(1,12):
        for t in T:assert qdot(b,ph(t))*P['fac'](t)==AO,(s,name(t))
        N+=len(T);T=sorted({u for v in T for u in attach(v)})
        print('exact rooted count through',s,N,flush=True)
    assert N==3047 and len(T)==4766
    for t in T:
        err=qdot(b,ph(t))*P['fac'](t)-AO
        if err!=AZ:
            print('first exact size12 failure',name(t),K.to_sympy(err).evalf(12),flush=True)
            break
    else:raise AssertionError('This would be an upper!')
