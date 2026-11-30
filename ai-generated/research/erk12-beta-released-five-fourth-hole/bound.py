"""Independent exact raw matrix and leaf-graft replay at a split field place."""
from places import *

def pure(n):return Fp(Q(1,(n+1)*(n+2)))
def pzero(t):return Fp(1)/(nsize(t)*(nsize(t)+1))
def nsize(t):return 1+sum(map(nsize,t))
def ww(A,w):
    return [sum(w[i]*A[i][j]for i in range(j+1,len(A))) for j in range(len(A))]
def bind(d,early,tail):
    x,y=d['x'],d['y'];e=Fp(E);j4=list(map(Fp,co(J)))
    hp=lambda q:q*pol(j4,q)
    A=[[Fp(Q(a)*E)for a in s.split()]for s in rows]
    Bo=[Fp(Q(a)*E)for a in weights.split()]
    T4=catalog(4);T5=catalog(5);T6=catalog(6)
    old=shape(A,T6)
    assert all(eq(Bo,old[t])==e**size(t)/size(t)for t in T6)
    A.append(rect([old[t]for t in T4],[x**size(t)/size(t)for t in T4],6,Fp,True))
    S=shape(A,T5)
    A.append(rect(list(S.values()),[y**size(t)/size(t)for t in T5],8,Fp,True))
    s0=[(eq(A[7],old[t])-x**size(t)/size(t))/hp(x)for t in T5]
    assert any(s0)and not hp(y)and hp(e)
    M=list(shape(A,T5).values())
    U=[rect(M,[Fp(1)/j if size(t)==j else Fp(0)for t in T5],9,Fp,True)for j in range(1,6)]
    Ht=rect(M,s0,9,Fp,True)
    def raw(q):
        return [sum(v*q**(k+1)for k,v in enumerate(a[:5]))+hp(q)*a[-1]for a in zip(*U,Ht,strict=True)]
    pads=lambda a,r:a+[Fp(0)]*(r-len(a))
    assert raw(x)==pads(A[7],9)and raw(y)==pads(A[8],9)
    c=[sum(R,Fp(0))for R in A]
    def append(q):
        A.append(pads(raw(q),len(A)));c.append(q)
    for u in early[:3]:append(u)
    A.append(pads(Bo,len(A)));c.append(e)
    E0=12
    append(early[3])
    for u in tail:append(u)
    assert len(A)==len(c)==19
    # Distinct functional shapes on physical source input.
    C6=list(shape(A,T6).values())
    src=[]
    for j in (9,10,11,12):
        Z=list(shape(A,T5).values())
        q0=rect(M,[-u[j]for u in Z],9,Fp,True)
        src.append(q0+[Fp(0)]*(j-9)+[Fp(1)])
    src.append(rect([u[:12]for u in C6],[-u[13]for u in C6],12,Fp,True)+[Fp(0),Fp(1)])
    assert all(not eq(src[-1],v[:14])for v in C6)
    for j,s0 in zip(range(9,14),src,strict=True):assert len(s0)==j+1 and s0[-1]==1
    idxs=[0,*range(7,12),*range(13,19)];oldidx=idxs[:-1]
    z=lambda i,idx:prod((c[i]-c[j]for j in idx if j!=i),start=Fp(1))
    nu=[1/z(i,idxs)if i in idxs else Fp(0)for i in range(19)]
    nv=[n*x for n,x in zip(nu,c,strict=True)]
    diff=lambda z:[a*j for j,a in enumerate(z)if j]
    def b0(j):
        if j==0:return d['p0']
        if j in range(1,7):return Fp(0)
        if j==8:return d['by']
        if j==12:return d['bE']
        t=c[j]
        return -pol(d['L3'],t)/(pol(d['R5'],t)*pol(diff(d['N']),t))
    b=[b0(i)for i in range(19)];p=[u*(1-v)for u,v in zip(b,c,strict=True)];bt=d['q0']
    assert all(b[i]for i in idxs+[12])and bt
    T1=lambda t:(1-t)/2
    sin=lambda v:-pol(d['K'],c[-1])+(v-c[-1])*Fp(Q(1,7))
    ss=[u*sin(v)for u,v in zip(nu,c,strict=True)]
    assert all(p[i]*T1(c[i])==nu[i]*pol(d['K'],c[i])for i in range(14,19))
    d1=lambda v:(pol(d['K'],v)+sin(v))/(p[-1]*(v-c[-1]))
    dlast=[d1(c[i])/z(i,oldidx)if i in oldidx else Fp(0)for i in range(18)]
    assert any(dlast)
    A[-1]=[a+b for a,b in zip(A[-1],dlast,strict=True)]
    Tgt=[u*T1(t)+v for u,t,v in zip(p,c,ss,strict=True)]
    amps=[]
    for j,u in reversed(list(zip(range(9,14),src,strict=True))):
        rho=lambda t:prod((t-c[i]for i in idxs if i<=j),start=Fp(1))
        value=[rho(c[i])if i in idxs and i>j else Fp(0)for i in range(19)]
        d0=eq(p,value);assert d0
        amp=(Tgt[j]-ww(A,p)[j])/d0
        amps.append(amp)
        for i in range(j+1,19):
            if value[i]:A[i]=[a+(amp*value[i]*u[k]if k<=j else Fp(0))for k,a in enumerate(A[i])]
    assert any(amps)
    # Check the scalar reference, all physical columns and honest endpoint.
    assert [sum(q,Fp(0))for q in A]==c and ww(A,p)==Tgt
    for j in range(12):
        assert eq(b,[q**j for q in c])+bt==Fp(1)/(j+1)
        if j<=10:assert eq(p,[q**j for q in c])==pure(j)
    assert not nu[12]and not nv[12]and ww(A,p)[12]
    out=[(u-v)/bt for u,v in zip(p,ww(A,b),strict=True)]
    A.append(out);assert sum(out,Fp(0))==1;c.append(Fp(1));b.append(bt);p.append(Fp(0))
    assert ww(A,b)==p
    return A,c,p,b,nu+[Fp(0)],nv+[Fp(0)],ss+[Fp(0)],dlast

def families(m):
    r=[()]
    def add(t):
        yield tuple(sorted(t+((),)))
        for j,x in enumerate(t):
            for v in add(x):yield tuple(sorted(t[:j]+(v,)+t[j+1:]))
    for j in range(m):
        yield from r
        if j+1<m:r=sorted({t for u in r for t in add(u)})
def replay(x):
    A,c,p,b,n0,n1,S,d=x
    D={};U={};N=[0]*6
    fail=None;pu=None
    for t in families(12):
        n=nsize(t)
        flat=all(nsize(u)<=5 for u in t)
        if n>10 and not flat:continue
        f=[prod((U[u][i]for u in t),start=Fp(1))for i in range(20)]
        D[t]=f
        if n<=10:assert not(eq(n0,f)or eq(n1,f));N[0]+=1
        if n<=9:assert not eq(d,f[:18]);N[1]+=1
        pp=eq(p,f);bb=eq(b,f)
        if n<=7:assert pp==pzero(t);N[2]+=1
        if n<=8:assert bb==Fp(1)/n;N[3]+=1
        if flat and n<=11:assert pp==pzero(t);N[4]+=1
        if flat:assert bb==Fp(1)/n;N[5]+=1
        if n==8 and pp!=pzero(t)and fail is None:fail=(t,pp-pzero(t))
        if n<=10:U[t]=[n*eq(r,f[:i])for i,r in enumerate(A)]
    assert N==[1205,486,85,200,572,913]
    assert eq(d,D[((),)*9][:18])
    assert fail
    print('Independent raw exact modular:',Fp.p,'pA, both V10, dV9, p7,b8,flat p11/b12',N,
          'p8 residual',str(fail[1]),flush=True)

if __name__=='__main__':
    z=scalar()
    for p,(d,early,tail,x)in search(z):
        # A split place allows all embeddings; checking several legal
        # chronologies is stronger than testing one lucky ordering.
        n=0
        for er in permutations(early):
            try:q=bind(d,er,tail)
            except (AssertionError,ValueError,ZeroDivisionError):continue
            replay(q);n+=1
            if n>=2:break
        assert n
