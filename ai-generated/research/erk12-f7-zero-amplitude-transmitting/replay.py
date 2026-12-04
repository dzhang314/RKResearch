#!/usr/bin/env python3
"""Fixed-pivot real certificate and original replay for the F7 zero-amplitude rank-two transmitter."""

import sympy as S
from functools import lru_cache
from math import prod
import mpmath as mp
F=S.Rational
N=11
PAT=[(i,j) for i in range(N) for j in range(i)]
def vdot(x,y):return sum(a*b for a,b in zip(x,y))
def kp(t):return t*(t-1)
def qp(t):return kp(t)**2
def qd(t):return 2*kp(t)*(2*t-1)
def poly(nodes):
    p=[1]
    for c in nodes:
        v=[0]*(len(p)+1)
        for j,z in enumerate(p):v[j]-=c*z;v[j+1]+=z
        p=v
    return p
def moment(pol,j=0,one=1):
    return sum(one*c/(i+j+1) for i,c in enumerate(pol))
def setup(a,cl,beta=0,frac=None):
    one=a*0+1;zero=a*0
    if frac is None:frac=one/8
    b=a+qp(a)/qd(a)
    T=[a,b]+list(cl)+[zero]
    assert len(T)==N
    nod=[T[-1],one]+T[1:-1]
    weights=[moment(poly(nod[:k]+nod[k+1:]),one=one)/prod(t-u for j,u in enumerate(nod)if j!=k)for k,t in enumerate(nod)]
    mass=[zero]+weights[2:]+[frac]
    head=[weights[1],weights[0]-frac]
    c=T[-2]
    beta0=2*a*c/3
    alpha=-a*c*c/2-beta*c
    L=[mass[i]*T[i]for i in range(N)]
    H=[[qd(t)for t in T],[t*qd(t)+qp(t)for t in T]]
    for d in range(2,6):H.append([kp(t)*prod(t-u for u in T[:d]) for t in T])
    E=[one]+[zero]*(N-1)
    return locals()
def linear(a,cl,beta=0,frac=None,shape3=False,xi=None,prepaid=0):
    dat=setup(a,cl,beta,frac)
    T,mass,H,E,L,alpha,beta0,zero,one=(dat[k]for k in ["T","mass","H","E","L","alpha","beta0","zero","one"])
    M=[];rhs=[];tags=[]
    def row(p,y,tag):
        M.append([p(i,j)for i,j in PAT]);rhs.append(y);tags.append(tag)
    for k in range(N-1):
        row(lambda i,j:(T[i]-a)if j==k else zero,
            mass[k]*(T[k]**2/2-a*T[k]),("M1",k))
        if k!=N-2:
            row(lambda i,j:(T[i]**2-beta0)if j==k else zero,
                mass[k]*(T[k]**3/3-beta0*T[k]),("Q2",k))
    for k in range(1,N-2):
        for d in range(1 if k==1 else 2):
            row(lambda i,j:H[d][j]if i==k else zero,
                -mass[k]*qp(T[k])*T[k]**d,("H5",k,d))
    for d,e in enumerate([E]+H[2:]):
        row(lambda i,j:e[j],vdot(L,e),("nu",d))
    if shape3:
        for k in range(N-2):
            row(lambda i,j:(T[i]**3+alpha+beta*T[j])if j==k else zero,
                mass[k]*T[k]**4/4+(alpha+beta*T[k])*L[k],("Q3",k))
    for d,e in enumerate([E]+H[2:4]):
        row(lambda i,j:T[i]**4*e[j],sum(x*t**5*h/5 for x,t,h in zip(mass,T,e)),("Q4",d))
    for d,e in enumerate([E]+H[2:5]):
        row(lambda i,j:T[i]**3*e[j],sum(x*t**4*h/4 for x,t,h in zip(mass,T,e)),("D3",d))
    if xi is not None:
        nu=charted_nu(dat,xi);dat["nu"]=nu
        row(lambda i,j:one if j==1 else zero,L[1]-nu[1],("nu_pivot",1))
        if prepaid:
            for d,e in enumerate([E]+H[2:5]):
                if prepaid==1 and d==3:continue
                row(lambda i,j:nu[i]/mass[i]*e[j],zero,("N",d))
            if prepaid>1:
                for d,e in enumerate([E]+H[2:4]):
                    row(lambda i,j:nu[i]*T[i]/mass[i]*e[j],zero,("nuTB",d))
    return M,rhs,tags,dat
def dense(w,zero=0):
    B=[[zero]*N for _ in range(N)]
    for (i,j),x in zip(PAT,w):B[i][j]=x
    return B

def next_column(dat,j):
    T,mass,a,v,bb=(dat[k]for k in ("T","mass","a","c","beta0"))
    r=mass[j]*(T[j]**2/2-a*T[j])
    s=mass[j]*(T[j]**3/3-bb*T[j])
    vv=3*(s-bb*r/a)/v**2
    ww=((v-a)*vv-r)/a
    return vv,ww
def charted_nu(dat,xi):
    T,mass,a,v,one,zero=(dat[k]for k in ("T","mass","a","c","one","zero"))
    U=T[1:-1];sig=[one/(kp(t)*prod(t-s for s in U if t!=s))for t in U]
    j=N-3
    m1=mass[j]*T[j]-sum(next_column(dat,j))
    m2=mass[j+1]*v*v/(2*a)
    at0=m1/sig[-2];at1=m2/sig[-1]
    x,y=U[-2:]
    P=lambda t:(at0*(y-t)+at1*(t-x))/(y-x)+xi*(t-x)*(t-y)
    return [zero]+[s*P(t)for s,t in zip(sig,U)]+[zero]
def tail_w(dat,nu,j):
    T,ma,a,c,bb=(dat[k]for k in ("T","mass","a","c","beta0"))
    if j==N-2:
        return [ma[j]*(T[j]*a-T[j]**2/2)/a]
    if j==N-3:return list(next_column(dat,j))
    assert j==N-4
    z0=ma[j]*T[j]-nu[j]
    z1=ma[j]*T[j]**2/2-a*nu[j]
    z2=ma[j]*T[j]**3/3-bb*nu[j]
    o,v=T[-3:-1]
    x=(z2-v*z1)/(o*(o-v));y=(z2-o*z1)/(v*(v-o))
    return [x,y,z0-x-y]
def ranktwo(a,cl,xi):
    M,rhs,tags,d=linear(a,cl,xi=xi,prepaid=2)
    T,ma,nu,H,E,v,bb,one=(d[k]for k in ("T","mass","nu","H","E","c","beta0","one"))
    eta=v/(3*v-2*T[-3])
    d["eta"]=eta
    zd=N-5
    def Npred(j):return eta*(T[j]-v)*nu[j]
    nweights=[nu[i]/ma[i]for i in range(zd+1,N)]
    w=small_solve([[one]*4,[T[i]for i in range(zd+1,N)],[T[i]**2 for i in range(zd+1,N)],nweights],
        [ma[zd]*T[zd]-nu[zd],ma[zd]*T[zd]**2/2-a*nu[zd],ma[zd]*T[zd]**3/3-bb*nu[zd],Npred(zd)])
    M.append([nu[i]/ma[i]*int(k==zd)for i,k in PAT]);rhs.append(Npred(zd));tags.append(("N",zd))
    jd=N-4
    wr=tail_w(d,nu,jd)
    nactual=sum(nu[i]*z/ma[i]for i,z in enumerate(wr,jd+1))
    gate=nactual-Npred(jd)
    dd=[]
    for j,w0 in [(zd,w),(jd,wr),(N-3,tail_w(d,nu,N-3)),(N-2,tail_w(d,nu,N-2))]:
        dd.append(sum(T[i]**3*z for i,z in enumerate(w0,j+1))-ma[j]*T[j]**4/4)
    U=T[1:-1];sj=[one/(kp(t)*prod(t-s for s in U if t!=s))for t in U]
    xx=T[zd:-1];yy=[n/sj[i-1]for i,n in enumerate(dd,zd)]
    def ev(t):return sum(w*prod((t-s)/(p-s)for s in xx if s!=p)for w,p in zip(yy,xx))
    DD=[d["zero"]]+[s*ev(t)for s,t in zip(sj,U)]+[d["zero"]]
    d["DD"]=DD
    for k,z in enumerate([E]+H[2:4]):
        M.append([DD[i]/ma[i]*z[j]for i,j in PAT]);rhs.append(d["zero"]);tags.append(("D3B",k))
    return M,rhs,tags,d,gate
X,z=S.symbols("X z")
raw_rows=[[],[F(1,5)],[F(3,40),F(9,40)],[F(44,45),F(-56,15),F(32,9)],
 [F(19372,6561),F(-25360,2187),F(64448,6561),F(-212,729)],
 [F(9017,3168),F(-355,33),F(46732,5247),F(49,176),F(-5103,18656)],
 [F(35,384),0,F(500,1113),F(125,192),F(-2187,6784),F(11,84)]]
A0=S.Matrix([r+[S.S(0)]*(7-len(r))for r in raw_rows])
D0=S.Matrix([
 [1,0,0,0,0,0,0],
 [-F(1337,240),0,F(8432,1113),-F(27,8),-F(2187,4240),F(66,35),0],
 [F(1409,160),0,-F(6432,371),F(287,16),-F(19683,8480),-F(143,35),-3],
 [-F(2033,480),0,F(1552,159),-F(233,16),F(24057,8480),F(11,5),4]])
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


mp.mp.dps=145
mp.iv.dps=140
pivot_trace=[]
fixed_pivot=None
pvindex=0
record=False
using_iv=False
arith=mp.mp
class Dual:
    __slots__=("v","g")
    def __init__(self,v,g=(0,0,0,0)):self.v=v;self.g=g
    @staticmethod
    def wrap(x):return x if isinstance(x,Dual)else Dual(x)
    def __add__(self,x):
        o=Dual.wrap(x)
        return Dual(self.v+o.v,tuple(a+b for a,b in zip(self.g,o.g)))
    __radd__=__add__
    def __neg__(self):return Dual(-self.v,tuple(-g for g in self.g))
    def __sub__(self,x):return self+-Dual.wrap(x)
    def __rsub__(self,x):return Dual.wrap(x)+-self
    def __mul__(self,x):
        o=Dual.wrap(x)
        return Dual(self.v*o.v,tuple(self.v*b+o.v*a for a,b in zip(self.g,o.g)))
    __rmul__=__mul__
    def __truediv__(self,x):
        o=Dual.wrap(x)
        v=self.v/o.v
        return Dual(v,tuple((a-v*b)/o.v for a,b in zip(self.g,o.g)))
    def __rtruediv__(self,x):return Dual.wrap(x)/self
    def __pow__(self,k):
        if not k:return Dual(self.v*0+1)
        s=self.v**(k-1)
        return Dual(s*self.v,tuple(k*s*g for g in self.g))
def freevalue(x):return x.v if isinstance(x,Dual) else x
def vscalar(x):
    if not isinstance(x,(int,S.Rational)):x=F(x)
    return arith.mpf(int(S.numer(x)))/int(S.denom(x))
def islive(x):
    val=freevalue(x)
    return (0 not in val) if using_iv and hasattr(val,'_mpi_') else val!=0
def pivot_size(x):return abs(freevalue(x))
def small_solve(m,y):
    global pvindex
    rows=[list(row)+[b]for row,b in zip(m,y)]
    n=len(rows)
    for k in range(n):
        if fixed_pivot is not None:
            q=fixed_pivot[pvindex];pvindex+=1
        else:
            q=max(range(k,n),key=lambda i:pivot_size(rows[i][k]))
            if record:pivot_trace.append(q)
        rows[k],rows[q]=rows[q],rows[k]
        d=rows[k][k]
        assert islive(d)
        tail=[z/d for z in rows[k][k+1:]]
        rows[k][k+1:]=tail
        for i in range(k+1,n):
            piv=rows[i][k]
            if not using_iv and not freevalue(piv) and (not isinstance(piv,Dual) or not any(piv.g)):continue
            rows[i][k+1:]=[z-piv*w for z,w in zip(rows[i][k+1:],tail)]
    w=[0]*n
    for i in range(n-1,-1,-1):
        w[i]=rows[i][-1]-sum(rows[i][j]*w[j]for j in range(i+1,n))
    return w
R=[0,1,2,19,3,5,20,21,4,6,22,23,34,7,8,24,25,39,35,9,10,26,27,42,40,36,28,13,29,30,47,43,41,37,12,33,38,15,51,48,44,45,11,31,46,32,14,52,49,50,17,16,18,54,55]
O=[53,56,57]
VAR=[8,4,0,1]
KAPPA=F("0.00000464382881264621")
BASE=list(map(F,["0.18041938305680452","0.9329564313396261","0.8639391526478162","0.7587651620666427",
 "0.5353275075137971","0.3793159164315705","0.2180325982948003","0.1286726117811707","0.06034813215702781"]))
def args(z):
    active=isinstance(z[0],Dual)
    wrap=Dual if active else (lambda x:x)
    coords=[wrap(vscalar(x))for x in BASE]
    for i,x in zip(VAR,z):coords[i]=x
    return coords[0],coords[1:],wrap(vscalar(KAPPA))
def core(z,extra=False):
    global pvindex
    pvindex=0
    a,cl,xi=args(z)
    M,rhs,tags,d,g=ranktwo(a,cl,xi)
    W=small_solve([M[i]for i in R],[rhs[i]for i in R])
    rr=[g]+[vdot(M[i],W)-rhs[i]for i in O]
    if fixed_pivot is not None:assert pvindex==len(fixed_pivot)
    if extra:return rr,d,W
    return rr
def J_at(z):
    zz=[Dual(x,tuple(int(i==j)for j in range(4)))for i,x in enumerate(z)]
    v=core(zz)
    return [x.v for x in v],[x.g for x in v]
def certify():
    global record,fixed_pivot,using_iv,arith
    z0=[vscalar(BASE[i])for i in VAR]
    def j(*x):return mp.matrix(J_at(list(x))[1])
    zero=mp.findroot(lambda *x:core(list(x)),z0,J=j,tol=mp.mpf("1e-127"),maxsteps=14)
    err=max(abs(x) for x in core(list(zero)))
    assert err<mp.mpf("1e-123")
    print("High precision centre:",*[mp.nstr(x,110)for x in zero],flush=True)
    record=True
    core(list(zero))
    record=False
    fixed_pivot=tuple(pivot_trace)
    J=mp.matrix(J_at(list(zero))[1])
    Y=(J**-1).tolist()
    center=[F(mp.nstr(v,115))for v in zero]
    inv=[[F(mp.nstr(v,105))for v in row]for row in Y]
    rho=F(1,10**88)
    using_iv=True;arith=mp.iv
    bb=lambda lo,hi:arith.mpf([vscalar(lo).a,vscalar(hi).b])
    box=[bb(x-rho,x+rho)for x in center]
    f0,_=J_at([vscalar(v)for v in center])
    _,jb=J_at(box)
    W=arith.matrix([[vscalar(v)for v in row]for row in inv])
    Err=arith.eye(4)-W*arith.matrix(jb)
    K=max(sum(abs(Err[i,j])for j in range(4))for i in range(4))
    E=max(abs(v)for v in W*arith.matrix(f0))
    assert K<arith.mpf("0.01") and E<vscalar(rho)/100
    print("Rigorous root: derivative norm bound", K,"centre correction",E,flush=True)
    return box

def left(v,B):
    return [sum(v[i]*B[i][j]for i in range(N))for j in range(N)]
def numdense(W):
    z=W[0]*0
    B=[[z]*N for _ in range(N)]
    for (i,j),x in zip(PAT,W):B[i][j]=x
    return B
def raw_tableau(dat,weighted):
    a,T,mass,head,nu=(dat[k]for k in ("a","T","mass","head","nu"))
    sqrt=arith.mpf(0);one=sqrt+1
    B=[weighted[0]]+[[z/mass[i]for z in weighted[i]]for i in range(1,N)]
    Dc=[[vscalar(D0[k,j])for j in range(7)]for k in range(4)]
    D=[[sum(Dc[k][j]*(1-t)**k for k in range(4))for j in range(7)]for t in T]
    I=[[sum(Dc[k][j]*(1-t)**(k+1)/(k+1)for k in range(4))for j in range(7)]for t in T]
    idx=list(range(7,17))+[18]
    w=-a/mass[-1]
    A=[[sqrt]*19 for _ in range(19)]
    for i in range(7):
        for j in range(i):A[i][j]=vscalar(A0[i,j])
    for i in range(N):
        row=A[idx[i]]
        for j in range(7):row[j]=I[i][j]-sum(B[i][k]*D[k][j]for k in range(i))
        for j in range(i):row[idx[j]]=B[i][j]
    for j in range(7):A[17][j]=I[0][j]+sum(nu[k]*D[k][j]for k in range(N))
    for j in range(N-1):A[17][idx[j]]=-nu[j]
    A[18][17]=w;A[18][7]-=w
    score=[head[0]]+[sqrt]*5+[head[1]]+[one]+mass[1:-1]+[-one,mass[-1]]
    return A,score,B,idx
def close(v,r="1e-26"):
    return (0 in v and v.delta<arith.mpf(r)) if using_iv else abs(v)<arith.mpf(r)
def mid(v):return mp.mp.make_mpf(v.mid._mpi_[0]) if hasattr(v,'_mpi_') else v
def verify(z):
    gg,dat,W=core(z,True)
    assert all(close(x)for x in gg),gg
    G=numdense(W)
    A,scores,B,idx=raw_tableau(dat,G)
    a0,T,mass,nu,H,E,eta=(dat[k]for k in ("a","T","mass","nu","H","E","eta"))
    assert all(islive(x)for x in mass[1:]+dat["head"])
    assert all(0<x and x<1 for x in T[:-1])
    assert all(abs(x-y)>arith.mpf(".03")for i,x in enumerate(T)for y in T[:i])
    assert islive(B[1][0]) and all(islive(x)for x in (eta,qd(a0)))
    assert all(A[i][j]==0 for i in range(19)for j in range(i,19))
    c=list(map(sum,A))
    expected=[vscalar(sum(raw_rows[i]))for i in range(7)]+[1-t for t in T[:-1]]+[1-a0,arith.mpf(1)]
    assert all(close(x-y)for x,y in zip(c,expected))
    assert all(close(vdot(scores,[c[k]**j for k in range(19)])-vscalar(F(1,j+1)))for j in range(11))
    for i in range(1,N):
        for j in range(2):assert close(vdot(B[i],H[j])+qp(T[i])*T[i]**j)
    symbolic_nu=[mass[i]*T[i]-sum(G[j][i]for j in range(N))for i in range(N)]
    assert all(close(x-y)for x,y in zip(symbolic_nu,nu))
    Qrows=[[sum(T[i]**j*G[i][k]for i in range(N))for k in range(N)]for j in range(6)]
    D3=[q-ma*t**4/4 for q,ma,t in zip(Qrows[3],mass,T)]
    D4=[q-ma*t**5/5 for q,ma,t in zip(Qrows[4],mass,T)]
    D5=[q-ma*t**6/6 for q,ma,t in zip(Qrows[5],mass,T)]
    beta0=2*a0*T[-2]/3
    assert all(close(q+a0*v-ma*t**2/2)for q,v,ma,t in zip(Qrows[1],nu,mass,T))
    assert all(close(q+beta0*v-ma*t**3/3)for q,v,ma,t in zip(Qrows[2],nu,mass,T))
    nn=left(nu,B)
    assert all(close(z-eta*(t-T[-2])*v)for z,t,v in zip(nn,T,nu))
    assert all(close(x-y)for x,y in zip(D3,dat["DD"]))
    assert all(close(vdot(nu,h))for h in [E]+H)
    assert all(close(vdot(nn,h))and close(vdot(D3,h))for h in [E]+H[:5])
    for h in [E]+H[:4]:
        assert all(close(vdot(q,h))for q in [left([x*t for x,t in zip(nu,T)],B),
                     left(nn,B),left(D3,B),D4])
    assert all(close(vdot(D5,h))for h in H[:2])
    # These literal physical coefficient tests are supplemental to the exact
    # proof from the contracted equations and the true grade filtration.
    print("Verified physical honesty, the actual rank-two N identity, and all paid row transports.",flush=True)
    @lru_cache(None)
    def actual(tree):
        v=[arith.mpf(1)]*19
        for child in tree:
            y=actual(child);k=n(child)
            v=[v[i]*k*sum(A[i][j]*y[j]for j in range(i))for i in range(19)]
        return v
    def hval(t,y):
        P=S.Poly(globals()["h"](t),X)
        return sum(vscalar(c)*y**k[0]for k,c in P.terms())
    ext=next(t for t in trees(5) if islive(hval(t,1-a0)))
    q=actual((ext,));assert islive(q[7]-(1-a0)**5) and close(q[7]-q[17])
    assert islive(actual(((ext,),))[8]-(1-T[1])**6)
    hits=0;mirror=None;witness=None
    for k in range(1,12):
        for t in trees(k):
            y=actual(t)
            r=vdot(scores,y)-vscalar(F(1,k))
            assert close(r),(k,t,r)
            if k<=9:assert close(y[17]-y[7])
            if k==10 and islive(y[17]-y[7])and mirror is None:mirror=y[17]-y[7];witness=t
            hits+=1
    assert hits==3047
    assert mirror is not None
    # For this subtree size the transmission can be removed without changing
    # the subtree itself, because every parent that uses it sees only lower
    # grade mirror differences. The order-eleven unary condition changes.
    assert islive(-a0*mirror)
    assert any(islive(actual(t)[18]-actual(t)[6])for k in range(5,11)for t in trees(k))
    r=vdot(scores,[t**11 for t in c])-vscalar(F(1,12))
    assert islive(r)
    print("All 3,047 original rooted weights through eleven; blocked unary changes by",mp.nstr(mid(-a0*mirror),20),flush=True)
    print("Strict size-twelve bush residual:",r,flush=True)
    print("Actual reflected clocks:",*[mp.nstr(mid(t),22)for t in T],flush=True)
if __name__=="__main__":
    z=certify()
    verify(z)
