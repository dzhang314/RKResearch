"""Exact real 19-stage order-eleven half-contact extension; see its proof."""

"""Generic exact formulas for the real moving half-contact order-eleven candidate."""
from flint import fmpq as Q, fmpq_poly as PP
from math import prod
from itertools import product
z=Q(0);o=Q(1);X=PP([z,o]);K=X*(X-Q(1,4))*(X-Q(1,2))
H={j:[K*X**i for i in range(j-3)]for j in range(7,12)}
H[6]=[K,K*(4*X-1)**2]
fun=lambda h,s:(h*(1-X**(s+1))).integral()(o)/(s+1)
J9=[(0,K*X),(1,K)]
test9=[(0,K*X**3),(1,H[6][1])]
IDX=[(i,j)for i in range(8)for j in range(i)]
free=(1,2,4,5,6,7)
G0=("0.0745537442538852","0.910472276808523","0.6938175990664452",
    "0.17066687432057673","0.7444135058527392","0.86761177122244")
def gates(g,cast,solve,raw=False):
    Z,O=cast(z),cast(o);half=cast(Q(1,2));quarter=cast(Q(1,4));n=10
    def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z)
    def hval(h,x):
        y=Z
        for a in reversed(h.coeffs()):y=y*x+cast(a)
        return y
    def nodes(a):
        p=[O]
        for x in a:
            p=[-x*p[0]]+[u-x*v for u,v in zip(p[:-1],p[1:],strict=True)]+[p[-1]]
        return p
    def integ(p,k=0):return sum((x/(j+1+k)for j,x in enumerate(p)),Z)
    c=[O]*n;c[8]=half
    for i,x in zip(free,g,strict=True):c[i]=x
    pp=nodes([Z,quarter]+c[1:9])
    D=integ(pp)
    c[0]=integ(pp,1)/D
    cs=[Z,quarter]+c[:9]
    ww=[]
    for i,x in enumerate(cs):
        other=cs[:i]+cs[i+1:]
        ww.append(integ(nodes(other))/prod((x-y for y in other),start=O))
    b=ww[2:]+[O];b[3]-=O
    q0=[w*(1-x)for w,x in zip(b,c,strict=True)]
    q1=[w*(1-x*x)/2 for w,x in zip(b,c,strict=True)];q1[8]=q0[8]
    q2star=[w*(1-x**3)/3 for w,x in zip(b,c,strict=True)]
    l7=(q0[7]-q1[7])/((1-c[8])*b[8])
    alpha=(q0[7]+b[8]*(c[8]**2-1)*l7-q2star[7])/l7
    delta=b[8]*(c[8]-c[7])*(c[8]-1)-alpha
    l6=(q2star[6]-(1+c[7])*q1[6]+c[7]*q0[6])/delta
    eta=[1/(hval(K,x)*prod((x-y for j,y in enumerate(c[:8])if j!=i),start=O))for i,x in enumerate(c[:8])]
    e1=(l7/eta[7]-l6/eta[6])/(c[7]-c[6]);e0=l6/eta[6]-e1*c[6]
    L8=[(e0+e1*x)*a for x,a in zip(c[:8],eta,strict=True)]+[Z,Z]
    def line(L,V,y):
        B=(L[9]/b[9]-L[8]/b[8])/(c[9]-c[8])
        A=L[9]/b[9]-B*c[9]
        h=[l-(A+B*x)*w for l,x,w in zip(L,c,b,strict=True)]
        return [h[i]*V[j]for i,j in IDX],y-A*dot(q0,V)-B*dot(q1,V)
    def eye(i):return [O if i==j else Z for j in range(n)]
    def hv(h):return [hval(h,x)for x in c]
    AA=[];yy=[]
    def add(L,V,y):
        row,z=line(L,V,y);AA.append(row);yy.append(z)
    for s in range(2,6):
        for h in H[11-s]:add([w*x**s for w,x in zip(b,c,strict=True)],hv(h),cast(fun(h,s)))
    for h in H[9]:add(eye(8),hv(h),Z)
    add([w*x*x-(alpha if i==8 else Z)for i,(w,x)in enumerate(zip(b,c,strict=True))],eye(6),q2star[6])
    for r,h in [(0,h)for h in H[6]]+J9:add([k*x**r for k,x in zip(L8,c,strict=True)],hv(h),Z)
    m=solve(AA,yy)
    B=[[Z for j in range(n)]for i in range(n)]
    for a,(i,j)in zip(m,IDX,strict=True):B[i][j]=a
    B[8]=[(q0[j]-q1[j]-sum((b[i]*(1-c[i])*B[i][j]for i in range(8)),Z))/(b[8]*(1-c[8]))for j in range(n)]
    B[9]=[(q0[j]-sum((b[i]*B[i][j]for i in range(9)),Z))/b[9]for j in range(n)]
    BB=lambda v:[dot(row,v)for row in B]
    qout=[b[i]*c[i]**3 for i in range(n)]
    def E(r,h):return dot(B[8],[v*x**r for v,x in zip(BB(hv(h)),c,strict=True)])
    double=lambda h:BB(BB(hv(h)))
    F=[E(r,h)for r,h in test9]+[dot(B[8],double(h))for h in H[6]]+[
        dot(qout,double(h))-cast(fun(h.integral(),3))for h in H[6]]
    if raw:return F,c,b,ww,B,L8,D,delta,AA
    return F

from flint import arb,arb_mat,fmpq_mat,ctx
ctx.prec=750
num=4
ZB=arb(0)
Dzero=(ZB,)*num
class A:
    __slots__=('v','d')
    def __init__(self,v=0,d=None):
        if isinstance(v,A):self.v=v.v;self.d=v.d
        else:self.v=arb(v);self.d=tuple(d)if d is not None else Dzero
    def __add__(self,y):
        y=A(y);return A(self.v+y.v,(a+b for a,b in zip(self.d,y.d,strict=True)))
    __radd__=__add__
    def __neg__(self):return A(-self.v,(-x for x in self.d))
    def __sub__(self,y):return self+-A(y)
    def __rsub__(self,y):return A(y)+-self
    def __mul__(self,y):
        y=A(y);return A(self.v*y.v,(a*y.v+b*self.v for a,b in zip(self.d,y.d,strict=True)))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=A(y);assert 0 not in y.v
        u=self.v/y.v;return A(u,((a-u*b)/y.v for a,b in zip(self.d,y.d,strict=True)))
    def __rtruediv__(self,x):return A(x)/self
    def __pow__(self,n):
        assert n>=0
        if not n:return A(1)
        return A(self.v**n,(n*self.v**(n-1)*a for a in self.d))

def precondition(M):
    cols=M.ncols();rows=M.nrows()
    assert cols==rows
    R=fmpq_mat([[M[i,j].mid().fmpq()for j in range(cols)]for i in range(rows)]).inv()
    R=arb_mat([[arb(R[i,j])for j in range(cols)]for i in range(rows)])
    P=R*M
    assert max(sum((abs(arb(i==j)-P[i,j])for j in range(cols)),ZB)for i in range(rows))<arb(Q(1,100))
    return R,P
def asol(a,b):
    n=len(a);M=arb_mat([[x.v for x in r]for r in a]);v=arb_mat(n,1,[x.v for x in b])
    R,P=precondition(M)
    X=P.solve(R*v)
    assert all(x.is_finite()for x in X.entries())
    W=[]
    for i in range(n):
        W.append([b[i].d[j]-sum((a[i][k].d[j]*X[k,0]for k in range(n)),ZB)for j in range(num)])
    DX=P.solve(R*arb_mat(W))
    assert all(x.is_finite()for x in DX.entries())
    return [A(X[i,0],(DX[i,j]for j in range(num)))for i in range(n)]
def bsol(a,b):
    R,P=precondition(arb_mat(a))
    return list(P.solve(R*arb_mat(len(a),1,b)).entries())

def mulnode(ns,cast):
    Z,O=cast(z),cast(o);p=[O]
    for u in ns:p=[-u*p[0]]+[a-u*b for a,b in zip(p[:-1],p[1:],strict=True)]+[p[-1]]
    return p
def mom(p,k=0):return sum((x/(j+1+k)for j,x in enumerate(p)),p[0]*0)
def statepoly(t,u,cast,solve,companion):
    Z=cast(z);nodes=[Z,cast(Q(1,4)),cast(Q(1,2)),t]
    if companion:nodes.append(u)
    p=mulnode(nodes,cast);n=3 if companion else 4
    A=[[mom(p,j+k)-mom(p,j+k+1)for k in range(n)]for j in range(n)]
    Ip=K.integral()
    Qh=[cast(Ip[k])for k in range(7)]
    if companion:
        Ip2=H[6][1].integral()
        Qh=[cast(Ip2[k])-(4*t-1)**2*z for k,z in enumerate(Qh)]
    y=[mom(Qh,j)-mom(Qh,j+1)for j in range(n)]
    q=solve(A,y)
    V=[sum((q[k]*p[j-k]for k in range(n)if 0<=j-k<len(p)),Z)for j in range(8)]
    return V,Qh,mom(Qh)-mom(V),q[-1]
Sig=Q(-1,9513504)
def qsolve(A,y):
    return list(fmpq_mat(A).solve(fmpq_mat(len(A),1,y)).entries())
# Exact rational verification of two conditional polynomial identities.
# The determinant-cleared residuals have degree <= 4 in t for the first
# identity, and bidegree <= (5,3) in (t,u) for the second.
for t0 in map(Q,range(-5,0)):
    P0,H0,d,a=statepoly(t0,Q(0),Q,qsolve,False)
    assert mom(P0,5)-mom(H0,5)+d-a*Sig==0
for t0 in map(Q,range(-8,-2)):
    for u0 in map(Q,range(-13,-9)):
        P0,H0,d,a=statepoly(t0,u0,Q,qsolve,True)
        d4=mom(P0,3)-mom(P0,4)-mom(H0,3)+mom(H0,4)
        d5=mom(P0,5)-mom(H0,5)+d-a*Sig
        assert d5+3*d4==0
print('two exact rational state-moment identities; five + 6x4 coefficient-degree grids')
from fractions import Fraction
Cq0=[Q(k.numerator,k.denominator)for k in map(Fraction,["0.0745537442620336249058843216343685619259501440739067239553815874715424185817394932183228","0.910472276804989630488990591856701454024770273162713553063240192918679824488941775266016","0.69381759908861980375469690952400930421890793751581098325132280824846659339736547606914","0.170666874312375384996973938191913085651351800342047582983397175985576492157879270234335","0.744413505857980940683752330995524203076000983267227957249961884214205392641332068899784","0.86761177122509650942460231384363572847125507182663995748600707667114562375440039476265"])]
iv=(0,1,3,5)
Cq=[Cq0[j]for j in iv]
def exact_four(x,cast,solve,raw=False):
    xx=[cast(q)for q in Cq0]
    for i,y in zip(iv,x,strict=True):xx[i]=y
    F,c,b,ww,B,L8,D,delta,AA=gates(xx,cast,solve,True)
    hh=K*X**4
    vals=[sum((cast(a)*u**j for j,a in enumerate(hh.coeffs())),cast(0))for u in c]
    R=[sum((u*v for u,v in zip(row,vals,strict=True)),cast(0))for row in B]
    more=sum((u*v for u,v in zip(L8,R,strict=True)),cast(0))
    N=mulnode([cast(z),cast(Q(1,4))]+c[:9],cast)
    sigma=mom(N,1)
    p,h,d,a=statepoly(c[0],c[1],cast,solve,True)
    G4=mom(p,3)-mom(p,4)-mom(h,3)+mom(h,4)
    G=[F[0],more,sigma-cast(Sig),G4]
    return (G,c,b,ww,B,L8,D,delta,AA)if raw else G
rad=Q(1,10**61)
I=[[arb(i==j)for i in range(num)]for j in range(num)]
Cc=[arb(x)for x in Cq]
Cx=[arb(x,arb(rad))for x in Cq]
Fc=exact_four([A(c,d)for c,d in zip(Cc,I,strict=True)],A,asol)
Fx=exact_four([A(c,d)for c,d in zip(Cx,I,strict=True)],A,asol)
pre=fmpq_mat([[v.mid().fmpq()for v in f.d]for f in Fc]).inv()
def left(i,v):return sum((arb(pre[i,j])*x for j,x in enumerate(v)),ZB)
z0=max(abs(left(i,[f.v for f in Fc]))for i in range(num))
ks=[sum((abs(I[i][j]-left(i,[f.d[j]for f in Fx]))for j in range(num)),ZB)for i in range(num)]
k0=max(ks)
print('center correction and contraction',z0.str(11),k0.str(11))
assert z0<arb(Q(1,10**66)) and k0<arb(Q(1,10**12))
assert z0+arb(rad)*k0<arb(rad)
G,c,b,ww,B,L8,D,delta,AA=exact_four(Cx,arb,bsol,True)
assert all(0 in x for x in G)
assert all(0 in x-y for x,y in zip(B[8],L8,strict=True))
scalar=[arb(0),arb(Q(1,4))]+c[:9]
assert all(abs(x-y)>arb('0.011')for i,x in enumerate(scalar)for y in scalar[:i])
assert min(abs(q)for q in b)>arb('1e-5')
assert any(abs(x)>arb('1e-2')for x in B[8])
# Actual uniqueness of the two reconstructed size-six source states.
def state_minor(ids,mark):
    Q0=[[b[i]*c[i]**s for i in ids]for s in range(6)]
    Q0 += [[L8[i]*c[i]**s for i in ids]for s in range(mark)]
    det=arb_mat(Q0).det()
    assert 0 not in det
    return det
mk=state_minor(list(range(1,8))+[9],2)
mw=state_minor(list(range(2,8))+[9],1)
rowB=[sum((u*v for u,v in zip(L8,r,strict=True)),ZB)for r in zip(*B,strict=True)]
dr=arb_mat([[L8[i],c[i]*L8[i],rowB[i]]for i in (4,5,7)]).det()
assert 0 not in dr
print('state uniqueness and third-mark minors',*[x.str(15)for x in (mk,mw,dr)])
print('exact real four-gate root radius',arb(rad).str(11),'live gap, masses, late contact')

from pathlib import Path
from os import environ
from hashlib import sha256
from runpy import run_path
from functools import cache
Rdir=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
src=Rdir/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(src.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
P=run_path(str(src))
ff0,DD0,_=P['front']()
fA=[[arb(Q(u.numerator,u.denominator))/2 for u in row]for row in ff0]
Dcf=[[Q(u.numerator,u.denominator)*2**i for u in row]for i,row in enumerate(DD0)]
ADpol=[PP(list(r))for r in zip(*Dcf,strict=True)]
def val(h,y):
    z=arb(0)
    for u in reversed(h.coeffs()):z=z*y+arb(u)
    return z
Afull=[r[:]for r in fA]
for i,x in enumerate(c):
    r=[val(P0.integral(),x)-sum((B[i][j]*val(P0,c[j])for j in range(i)),arb(0))for P0 in ADpol]
    Afull.append(r+B[i][:i])
assert len(Afull)==19 and all(len(a)==i for i,a in enumerate(Afull))
bo=[ww[0]]+[arb(0)]*7+[ww[1]]+b
Z,O=arb(0),arb(1)
def dot(x,y):return sum((u*v for u,v in zip(x,y,strict=True)),Z)
@cache
def n(t):return 1+sum(map(n,t))
@cache
def tf(t):return n(t)*prod(map(tf,t))
@cache
def Phi(t):
    return [prod((dot(row,Phi(u)[:i])for u in t),start=O)for i,row in enumerate(Afull)]
def graft(t):
    yield tuple(sorted(t+((),)))
    for j,u in enumerate(t):
        for w in graft(u):yield tuple(sorted(t[:j]+(w,)+t[j+1:]))
S0=[{()}]
for _ in range(11):S0.append({u for t in S0[-1]for u in graft(t)})
S1=[];L=[]
def multis(total,k):
    if not total:yield ();return
    for i in range(k,len(L)):
        u=L[i]
        if n(u)<=total:
            for s in multis(total-n(u),i):yield tuple(sorted((u,)+s))
for m in range(1,13):
    S1.append(set(multis(m-1,0)))
    L+=sorted(S1[-1])
assert S0==S1 and list(map(len,S0))==[1,1,2,4,9,20,48,115,286,719,1842,4766]
@cache
def U(t):return [n(t)*dot(row,FP(t)[:i])for i,row in enumerate(Afull)]
@cache
def FP(t):
    cc=[U(u)for u in t]
    return [prod((v[i]for v in cc),start=O)for i,row in enumerate(Afull)]
e=Z;checks=0;fail0=None;diff0=None
for l,(u0,u1) in enumerate(zip(S0,S1,strict=True),1):
    if l<=11:
        for t in u0:
            r=dot(bo,Phi(t))-arb(Q(1,tf(t)))
            assert 0 in r
            assert abs(r)<arb('1e-22')
            e=max(e,r.abs_upper())
        for t in u1:
            r2=dot(bo,FP(t))-arb(Q(1,l))
            assert 0 in r2
            assert abs(r2)<arb('1e-22')
            e=max(e,r2.abs_upper())
        checks+=len(u0)
    for t in sorted(u0):
        if l==12 and fail0 is None:
            d=dot(bo,Phi(t))-arb(Q(1,tf(t)))
            z=dot(bo,FP(t))-arb(Q(1,l))
            if 0 not in d and 0 not in z:
                assert (d*arb(Q(tf(t),l))).overlaps(z);fail0=(t,d,z)
        if 0 not in FP(t)[17]-FP(t)[7] and diff0 is None:
            diff0=(l,t,(FP(t)[17]-FP(t)[7]))
    # The two recurrences are independent and the rooted-graft sets are cross-checked.
assert checks==3047 and fail0 is not None and e<arb('1e-22')
assert diff0 is not None and diff0[0]==10
print('two independent original tree recursions: exactly',checks,'equalities through size eleven; max radius/abs',e.str(15))
print('strict nonzero original order-twelve residual',fail0[0],fail0[1].str(16))
print('live late half-contact first unequal original profile',diff0[0],diff0[1],diff0[2].str(14))
