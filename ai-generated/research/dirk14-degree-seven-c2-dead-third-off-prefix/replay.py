#!/usr/bin/env python3
"""Rigorous real scalar root and four original raw reverse rows with a dead weight."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import sys
from identities import verify

root=Path(__file__).resolve().parents[1]
old=root/"dirk14-degree-seven-c2-two-anchor-nontilt-old-fixture"
assert sha256((old/"SHA256SUMS").read_bytes()).hexdigest()=="8c5273bc9b73c8fd2e749c8c57a9c3dda29b8bf026bfeabf1d413edfa7ca4cb9"
sys.path.insert(0,str(old))
sp=spec_from_file_location("old_exact",old/"replay.py")
src=module_from_spec(sp); sp.loader.exec_module(src); sys.path.pop(0)
A,arb,live,ball=src.A,src.arb,src.live,src.ball
zero,one=A(0),A(1)
def sgn(a):
    return (1 if a>0 else -1 if a<0 else 0)
def sm(xs):
    return sum(xs,A(0))
def plus(P,Q):
    return [(P[k] if k<len(P) else A(0))+(Q[k] if k<len(Q) else A(0)) for k in range(max(len(P),len(Q)))]
def mul(P,Q):
    Z=[A(0) for _ in range(len(P)+len(Q)-1)]
    for i,a in enumerate(P):
        for j,b in enumerate(Q):
            Z[i+j]+=a*b
    return Z
def scale(P,v):
    return [p*v for p in P]
def at(P,x):
    y=A(0)
    for p in reversed(P): y=y*x+p
    return y
def der(P):
    return [i*p for i,p in enumerate(P) if i]
def factors(xs):
    Z=[A(1)]
    for x in xs:Z=mul(Z,[-x,A(1)])
    return Z
def ip(xs,ys):
    R=[A(0)]
    for j,x in enumerate(xs):
        G=factors([y for k,y in enumerate(xs) if k!=j])
        D=at(G,x); assert live(D)
        R=plus(R,scale(G,ys[j]/D))
    return R
def bisection(fn,lo,hi,n):
    sl,sh=sgn(fn(A(lo))),sgn(fn(A(hi)))
    assert sl*sh==-1
    for _ in range(n):
        mi=(lo+hi)/2
        si=sgn(fn(A(mi)))
        if not si:break
        if si==sl:lo=mi
        else:hi=mi
    return ball(lo,hi)
def det(M):
    D=[A(0)]
    for p in permutations(range(len(M))):
        R=[A(1)]
        for i,j in enumerate(p): R=mul(R,M[i][j])
        n=sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
        D=plus(D,scale(R,(-1)**n))
    return D

def fixture():
    contract=src.contraction
    src.contraction=lambda cs,ra:contract(cs,A("1e-48"))
    qold=src.rootbase()
    C0=qold["contact"]
    c12=bisection(lambda x:C0(x)[0],F(19,50),F(39,100),112)
    assert live(C0(c12)[1])
    Xold=[A(0),A(1),1-qold["p"],1-qold["y"],1-c12]
    B=factors(Xold)
    BB=[sm(v/(i+j+1) for j,v in enumerate(B)) for i in range(14)]
    x=A(F(7907,20000)); zd=A(F(1,2)); ymid=F(7947,10000); mid=A(ymid)
    tol=F(1,10000); rad=ball(-tol,tol)
    tau=A(F(1,154594440))
    L=[BB[j+1]-x*BB[j] for j in range(12)]
    def dpoly(j):
        return [L[j+1]-mid*L[j],-L[j]]
    mat=[[dpoly(i+j) for j in range(4)] for i in range(4)]
    rhs=[scale(dpoly(i+4),-1) for i in range(4)]
    rhs[3][0]-=tau
    DD=det(mat)
    NN=[det([[rhs[i] if j==k else mat[i][j] for j in range(4)] for i in range(4)]) for k in range(4)]+[DD]
    assert live(at(DD,rad))
    mxn=[A(0)]; myn=[A(0)]
    for k,V in enumerate(NN):
        mxn=plus(mxn,mul(V,[BB[k+1]-mid*BB[k],-BB[k]]))
        myn=plus(myn,scale(V,L[k]))
    rpoly=[mid/x,1/x]
    gate=plus(mul(plus(scale(rpoly,2),[A(-1)]),mxn),
              mul(mul(mul(rpoly,mul(rpoly,rpoly)),plus(rpoly,[A(-2)])),myn))
    f=lambda q:at(gate,q)
    assert sgn(f(A(-tol)))*sgn(f(A(tol)))==-1
    assert live(at(der(gate),rad))
    yy=bisection(f,-tol,tol,78)
    y=mid+yy
    pivot=at(DD,yy); assert live(pivot)
    R4=[at(N,yy)/pivot for N in NN[:4]]+[A(1)]
    roots=[bisection(lambda a:at(R4,a),F(lo,1000),F(hi,1000),61)
           for lo,hi in [(60,67),(156,194),(627,680),(933,939)]]
    Aoff=[x,y]+roots
    allx=Xold+Aoff+[zd]
    assert all(live(a-b) for i,a in enumerate(allx) for b in allx[i+1:])
    Q6=factors(Aoff); Q7=factors(Aoff+[zd])
    for j in range(4):
        residual=sm(BB[i+j]*p for i,p in enumerate(Q6))+(tau if j==3 else 0)
        assert residual.contains(0) and residual.rad() < A("1e-10")
    def cardinal_m(ys,j):
        C=factors([a for k,a in enumerate(ys) if k!=j])
        return sm(v*BB[i] for i,v in enumerate(C))
    Ms=[cardinal_m(Aoff,j) for j in range(6)]
    d6=der(Q6); d7=der(Q7)
    def pden(P,x):return at(B,x)*at(P,x)
    weights=[Ms[j]/pden(d6,a) for j,a in enumerate(Aoff)]
    assert all(live(v) for v in Ms+[pden(d6,a) for a in Aoff]+weights)
    r=y/x; v=zd/x
    assert r>2 and live(r-1) and live(v-1) and live(v-r)
    assert (((2*r-1)*Ms[0]-r**3*(2-r)*Ms[1]).contains(0))
    # Actual original zero-origin mass can be chosen freely; the old copy
    # receives the remainder of the unique total cardinal weight.
    w=[A(1),weights[0],weights[1],A(0)]
    kap=w[1]*pden(d7,x)/6
    H=[A(0),w[1]/6,kap/pden(d7,y),kap/pden(d7,zd)]
    assert all(live(s) for s in H[1:]+[kap,pden(d7,y),pden(d7,zd)])
    assert live(1-r) and live(1-v) and live(r-v)
    d2=(r**3/3+H[2]/w[2]-r*r/2)/(r*(r-1))
    b21=r*r/2-r*d2
    b20=r-b21-d2
    M=[[A(0)],
       [w[1]/(2*w[0]),A(F(1,2))],
       [w[2]*b20/w[0],w[2]*b21/w[1],d2],
       [H[3]/(r*w[0]),-H[3]/((r-1)*w[1]),H[3]/(r*(r-1)*w[2]),A(0)]]
    xs=[A(0),A(1),r,v]
    mark=lambda i,j:sm(M[i][k]*H[k]*xs[k]**j for k in range(i+1))
    R0=ip(xs[1:3],[mark(i,0)/H[i] for i in (1,2)])
    M[3][3]=at(R0,v)-mark(3,0)/H[3]
    assert all(live(a) for a in M[3])
    scalar=lambda i,j:sm(M[i][k]*w[k]*xs[k]**j for k in range(i+1))
    K=[[A(0)],[A(0)],[A(1)]]
    for j in range(3,6):
        ix=[1,2] if j==3 else [1,2,3]
        K.append(ip([xs[i] for i in ix],
                    [(scalar(i,j)-w[i]*xs[i]**(j+1)/(j+1))/H[i] for i in ix]))
    R=[R0]+[ip(xs[1:4],[mark(i,j)/H[i] for i in (1,2,3)]) for j in (1,2)]
    for i in range(4):
        for j in range(6):
            defect=scalar(i,j)-w[i]*xs[i]**(j+1)/(j+1)-H[i]*at(K[j],xs[i])
            assert defect.contains(0) and defect.rad()<A("1e-6")
        for j in range(3):
            defect=mark(i,j)-H[i]*at(R[j],xs[i])
            assert defect.contains(0) and defect.rad()<A("1e-6")
    print("Original old branches replayed; live quartic pivot on a rational sign bracket, strict gate derivative.")
    print("Six distinct live active off cardinals and a separated zero-weight label; true degree-13 and excess moments.")
    print("Four original raw reverse rows; zero helper has three live donor taps, live raw self, and nonzero true H input.")
    print("All 36 scoped scalar and marked row checks enclosed; exactness follows from the original identities.")
    return locals()
if __name__=="__main__":
    verify()
    fixture()
