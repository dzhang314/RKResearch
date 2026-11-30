"""Six fixed sites, adjustable signed phase and origin reserve, cubic movable donors."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-beta-virtual-five-two-paid-phase"))
from phase import *
from phase_replay import catalog,deg
from functools import lru_cache
from collections import namedtuple
from gate import T,interp
from time import perf_counter
START=perf_counter()
def msg(*x):print('%.2fs'%(perf_counter()-START),*x,flush=True)
U0=list(map(Q,['73390129/100000000','45609043/50000000','6/25','49/50','19/20']))
R=[l1(rem(mul([0]*j+[1],INV2),PANEL))for j in range(14)]
DE=(E-POLE)**2*(1-E)
def fun0(P):
    assert len(P)<=len(R)
    return sum(a*b for a,b in zip(P,R))
def fun(P,p0,pe):
    return fun0(P)-p0*P[0]/POLE**2-pe*pol(P,E)/DE
def clocks3(y,rs=U0,exact=True):
    fixed=[y]+[y*0+v for v in rs]
    B=nod(fixed);G=mul([0,-E,1],B)
    m=[fun0([0]*j+G)for j in range(6)]
    V=sol([[m[i+j]for i in range(3)]for j in range(3)],[-r for r in m[3:]])+[y*0+1]
    N=mul(B,V)
    pe=fun0([0]+N)*DE/(E*pol(N,E))
    p0=(fun0(N)-pe*pol(N,E)/DE)*POLE**2/N[0]
    if exact:assert all(not fun([0]*j+N,p0,pe)for j in range(5))
    rv=[fun([0]*j+[1],p0,pe)for j in range(9)]
    Num=[sum(N[i+j+1]*rv[j]for j in range(len(N)-i-1))for i in range(9)]
    return fixed,B,V,N,derivative(N),Num,p0,pe

def cfamily(pe):
    def lc(u,i):return prod((u-UF[j])/(UF[i]-UF[j])for j in range(3)if i!=j)
    return [QE*lc(Q(0),i)+(pe-QE)*lc(D0,i)for i in range(3)]

class W:
    """Root evaluation algebra over the oriented cubic coefficient field."""
    V=None
    __slots__=('a',)
    def __init__(a,v=0):
        if isinstance(v,W):a.a=v.a
        elif isinstance(v,list):a.a=rem([F(x)for x in v],W.V)
        else:a.a=[F(v)]+[F(0)]*2
    def __bool__(a):return any(a.a)
    def __eq__(a,b):return a.a==W(b).a
    def __add__(a,b):return W([u+v for u,v in zip(a.a,W(b).a,strict=True)])
    __radd__=__add__
    def __neg__(a):return W([-u for u in a.a])
    def __sub__(a,b):return a+-W(b)
    def __rsub__(a,b):return W(b)+-a
    def __mul__(a,b):return W(mul(a.a,W(b).a))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=W(b)
        if not any(b.a[1:]):return W([x/b.a[0]for x in a.a])
        M=[(b*W([0]*k+[1])).a for k in range(3)]
        return a*W(sol(list(map(list,zip(*M,strict=True))),[F(1),F(0),F(0)]))
    def __rtruediv__(a,b):return W(b)/a
    def __pow__(a,k):return pw(a,k)

@lru_cache(None)
def tp(k):
    C=W.V[::-1]
    if k==0:return F(3)
    return -sum(C[i]*tp(k-i)for i in range(1,k))-k*C[k]
def tc(u):return dot(W(u).a,[tp(k)for k in range(3)])
Base=namedtuple('Base','A p b c Az pz bz X EA EAz')
Control=namedtuple('Control','B extra S Sz L P Q')

def baseline(rs=U0):
    y=field()
    A,cols,k,_,_=raw_base(y,F)
    fixed,B,V,N,Np,U,p0,pe=clocks3(y,rs)
    for v in fixed[1:]:A.append(pad(row(v,cols,k),len(A)))
    c=[sum(a,F(0))for a in A]
    b=[p0]+[F(0)]*5+[p/(1-E)for p in cfamily(pe)]+[F(0)]+[b_at(v,Np,U)for v in fixed]
    p=[v*(1-x)for v,x in zip(b,c,strict=True)]
    assert len(c)==len(b)==len(A)==16 and all(p[i] and b[i]for i in [0,6,7,8]+list(range(10,16)))
    W.V=V;tp.cache_clear()
    X=W([0,1]);bz=b_at(X,Np,U);pz=bz*(1-X)
    AZ=row(X,cols,k);assert sum(AZ,W(0))==X and pz/pz==1 and bz/bz==1
    ea=[(p[j]-sum(b[i]*A[i][j]for i in range(j+1,16))-(tc(bz*AZ[j])if j<11 else 0))/B20 for j in range(16)]
    eaz=pz/B20
    h=[F(0)]*6+[F((E-POLE)*u)for u in UF]+[pol(HP,q)for q in c[9:]]
    k=[F(0)]*6+list(map(F,UF))+[Hk(q)for q in c[9:]]
    hz,kz=pol(HP,X),Hk(X)
    for j in range(12):
        assert dot(b,[z**j for z in c])+tc(bz*X**j)+B20==Q(1,j+1)
        if j<=10:assert dot(p,[z**j for z in c])+tc(pz*X**j)==Q(1,(j+1)*(j+2))
        if j>6:continue
        for v,vz in ((h,hz),(k,kz)):
            cV=[s*z**j for s,z in zip(v,c,strict=True)]
            assert not (dot(b,cV)+tc(bz*vz*X**j))
            if j<=5:assert not (dot(p,cV)+tc(pz*vz*X**j))
    for aa,az in ((h,hz),(k,kz)):
        for bb,bz1 in ((h,hz),(k,kz)):
            rr=[u*v for u,v in zip(aa,bb,strict=True)]
            rz=az*bz1
            assert not(dot(p,rr)+tc(pz*rz))
            assert all(not(dot(b,[u*v**i for u,v in zip(rr,c,strict=True)])+tc(bz*rz*X**i))for i in (0,1))
    return Base(A,p,b,c,AZ,pz,bz,X,ea,eaz)

def audit_real(rs=U0):
    y=yr()
    A,cols,k,aa,bb=raw_base(y,I,False)
    fixed,B,V,N,Np,W0,p0,pe=clocks3(y,rs,False)
    assert (p0-I(0)).sign()==1 and (I(Q0)-p0).sign()==1
    assert (pe-I(0)).sign()==1 and (I(QE)-pe).sign()==1
    positive=lambda p:p.sign()==1
    assert all(q.sign()for q in cfamily(pe)) and positive(A[10][9])
    iz=[ibro(V,Q(i,1000000),Q(j,1000000),142)
        for i,j in [(8660,8663),(90569,90572),(499996,499997)]]
    s=[I(0),I(E),I(X0),I(1),I(POLE)]+fixed+iz
    assert all((a-b).sign()for i,a in enumerate(s)for b in s[i+1:])
    assert all(b_at(u,Np,W0).sign()for u in fixed+iz)
    msg('Guarded independent reserves p0, pe',p0.show(),pe.show(),'; retained cubic clocks',*[r.show()for r in iz])
    return y,iz

def profiles(B,extra,Ts):
    A,p,b,c,Az,pz,bz,X,EA,EAz=B
    D={};P={}
    for t in Ts:
        n=deg(t)
        f=[prod(P[v][0][i]for v in t)for i in range(len(A))]
        z=prod((P[v][1]for v in t),start=W(1))
        e=prod((P[v][2]for v in t),start=F(1))
        D[t]=(f,z,e)
        P[t]=([n*(sum(a*f[j]for j,a in enumerate(r))+(tc(extra[i-11]*z)if i>=11 else 0))
               for i,r in enumerate(A)],n*sum((a*g for a,g in zip(Az,f[:11],strict=True)),W(0)),
              n*(dot(EA,f)+tc(EAz*z)))
    return D,P

if __name__=='__main__':
    baseline();audit_real()
