"""A real rational no-twin three-old 20-stage seed, cubic-honest scalar space."""
from pathlib import Path
from hashlib import sha256
from os import environ
from itertools import combinations,product
from math import prod
from functools import lru_cache
import sys,json
from flint import fmpq as Q, fmpq_mat
R=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
K=R/'erk12-f8-twelve-scalar-degreefive-eleven'/'kernel.py'
assert sha256(K.read_bytes()).hexdigest()=='da62cf2281122e6885a635b75d8d5a0ad85164797ab36db84f5299f4e153da36'
sys.path.insert(0,str(K.parent))
from kernel import nodal,mul,interp,ev,dot,solve,integK
O,Z=Q(1),Q(0)


def mesh():
    a=Q(1,3); u=Q(2,3)
    T=[3*a/2,Q(81,125),Q(783,1000),Q(33,1000),
       Q(27,250),Q(223,250),u*a,a]
    w=nodal(T,Q)
    d=integK(w,Q);assert d
    z=integK([Z,*w],Q)/d
    T.insert(6,z)
    assert len(set([Z,O,*T]))==11 and all(0<x<1 for x in T)
    assert not integK(nodal(T,Q),Q)
    M=[Z,O,*T]
    bN=[sum((v/(i+1)for i,v in enumerate(nodal(M[:j]+M[j+1:],Q))),Z)
        for j in range(len(M))]
    B=[r/prod(t-s for i,s in enumerate(M)if i!=j) for j,(r,t)in enumerate(zip(bN,M))]
    assert all(B)
    assert all(dot(B,[x**j for x in M],Z)==O/(j+1)for j in range(12))
    c=[x/bN[-1]for x in bN[2:]]
    return a,u,T,B,c


def reverse():
    a,u,T,B,c=mesh()
    y=[t/a for t in T]
    s,t,v=y[:3]
    assert s==Q(3,2) and y[-2:]==[u,O]
    G=[[s*s/2],solve([[O,s],[O,s*s]],[t*t/2,t**3/3])]
    q=Q(1,7)
    G += [[q,*solve([[s,t],[s*s,t*t]],[v*v/2-q,v**3/3-q])]]
    m0=[O,*y[:3]]
    S=interp(y[:3],[g0[0]*c0 for g0,c0 in zip(G,c)],Q)
    P=interp(y[:3],[(dot(g,[u**3 for u in m0],Z)-y0**4/4)*g0
                      for g,y0,g0 in zip(G,y,c)],Q)
    F=[[x**j for x in m0]for j in (1,2,3)]+[[O,Z,Z,Z]]
    for i,(x,g) in enumerate(zip(y[3:],c[3:]),start=3):
         row=solve(F,[x*x/2,x**3/3,x**4/4+ev(P,x,Z)/g,ev(S,x,Z)/g])
         G.append(row+[Z]*(i-3))
    assert len(G)==9
    # Literal old origin, raw u Euler and old 1 with its truthful quadratic.
    p=O/(2*u)
    A=[[],[u],[O-p,p],[],[u],[O-p,p],[]]
    A += [[x-sum(r,Z),Z,r[0],Z,Z,Z,Z,*r[1:]]for x,r in zip(y,G)]
    A += [[O/a]+[Z]*15]
    Y=[Z,u,O,Z,u,O,Z,*y,O/a]
    wt=[O,O,O,-O,-O,-O,B[0],*B[2:],B[1]]
    assert len(A)==len(Y)==len(wt)==17
    assert all(sum(r,Z)==x and len(r)<=i for i,(r,x) in enumerate(zip(A,Y)))
    assert all(all(j>=len(r) or not r[j]for j in (3,4,5,6,16))for r in A)
    assert all(not r[1]for r in A[7:])
    W={'':([O]*17,O)}
    for n in range(1,5):
        for vv in product('LY',repeat=n):
            w=''.join(vv)
            h,h0=W[w[1:]]
            v=[x*q for x,q in zip(Y,h)]if w[0]=='Y'else[dot(row,h,Z)for row in A]
            c0=h0 if w[0]=='Y'else h0/n
            W[w]=(v,c0)
            for m in (0,1,2):assert v[m]==v[m+3]
            if n<=3:assert all(v[7+i]==c0*x**n for i,x in enumerate(y))
            if n==4:
                eps=interp(y[:3],[(v[7+i]-c0*x**4)*c[i]for i,x in enumerate(y[:3])],Q)
                assert all((v[7+i]-c0*x**4)*c[i]==ev(eps,x,Z)for i,x in enumerate(y))
    dd=[v-q/2 for v,q in zip(W['LY'][0],W['YY'][0])]
    ld=[dot(row,dd,Z)for row in A]
    assert dd[1]==dd[4]==-u*u/2 and all(not q for i,q in enumerate(dd)if i not in (1,4,16))
    assert ld[2]==ld[5]==-u/4 and all(not q for i,q in enumerate(ld)if i not in (2,5))
    assert P[0]*S[1]!=P[1]*S[0] or P[0]*S[2]!=P[2]*S[0] or P[1]*S[2]!=P[2]*S[1]
    print('true pure old d and Ld are independent; all 31 actual words, scalar cubic honest and quartic rank two')
    print('all 11 actual scalar clocks rational, weight live, extra nodal moment exact; ninth completion',T[6])
    return a,A,Y,wt


def forward():
    src=R/'erk11-fourteen-joint-positive-shifts'/'opening.json'
    assert sha256(src.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
    d=json.loads(src.read_text());theta=Q(8,3)
    def r(v):
        a,b=v
        cs=lambda l:sum((Q(s)*theta**i for i,s in enumerate(l)),Z)
        return cs(a)/cs(b)
    F=[[r(v)/theta for v in f]for f in d['A']]
    E=[[r(v)*theta**i for v in f]for i,f in enumerate(d['Pi'])]
    assert E[0]==[O]+[Z]*7
    assert [sum(col,Z)for col in zip(*E)]==[Z]*7+[O]
    assert [sum((v/(i+1)for i,v in enumerate(col)),Z)for col in zip(*E)]==F[-1]+[Z]
    return F,E


def literal(a,L,Y,b):
    F,D=forward()
    G=[list(r)for r in F];b0=[Z]*8
    n=len(L);X=[O-a*y for y in Y];X0=[sum(r,Z)for r in F]+X[::-1]
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        v=[a*b[j]*(L[j][i]if i<len(L[j]) else Z)/b[i]for j in js]
        out=[ev([Z]+[x/(m+1)for m,x in enumerate(col)],X[i],Z)-
                    dot(v,[ev(col,X[j],Z)for j in js],Z)for col in zip(*D)]
        G.append(out+v);b0.append(b[i])
    ix=lambda i:8+n-1-i
    folds={ix(16):0,ix(6):7,ix(3):ix(6),ix(4):ix(14),ix(5):ix(15)}
    A=[];B=[];c=[];slot={}
    for j,row in enumerate(G):
        assert len(row)==j
        v=[Z]*len(A)
        for i,x in enumerate(row):v[slot[i]]+=x
        if j in folds:
            k=slot[j]=slot[folds[j]]
            assert v==A[k]+[Z]*(len(v)-k) and X0[j]==c[k]
            B[k]+=b0[j]
        else:
            slot[j]=len(A);A.append(v);B.append(b0[j]);c.append(X0[j])
    assert list(map(len,A))==list(range(20)) and all(sum(q,Z)==v for q,v in zip(A,c))
    assert len({tuple(r+[Z]*(20-len(r)))for r in A})==20
    print('five actual physical row identities, sum of all incoming weights/outputs, 20 distinct strict stages')
    return A,B


@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def density(t):return size(t)*prod(map(density,t))
@lru_cache(None)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def graft(t):
    T={tuple(sorted(t+((),)))}
    for i,v in enumerate(t):
        T.update(tuple(sorted(t[:i]+(w,)+t[i+1:]))for w in graft(v))
    return T


def physical_sources(A):
    F,D=forward()
    assert A[:8]==F
    @lru_cache(None)
    def wf(t):
        if not t:return [O]*8
        return [prod((dot(r,wf(u),Z)for u in t),start=O)for r in A[:8]]
    def source(t):
        n=size(t)
        f=[-dot(r,wf(t),Z)for r in D]+[Z]*(n-5)
        f[-1]=Q(n,density(t))
        p=[Z]*(n-2)
        for j in range(n-1,1,-1):
            p[j-2]=f[j]
            f[j-1]+=f[j]
            f[j]=Z
        assert not any(f)
        return p
    T=[()]
    for n in range(1,8):
        if n<=5:
            for t in T:assert [dot(r,wf(t),Z)for r in D]==[Q(n,density(t))if j==n-1 else Z for j in range(5)]
        if n==6:
            assert len(T)==20
            S=[source(t)+[Z]for t in T]
            assert fmpq_mat(S).rank()==3
        if n==7:
            L=[t for t in T if all(size(x)<=5 for x in t)]
            assert len(L)==28
            assert fmpq_mat(S+[source(t)for t in L]).rank()==5
        T=sorted({u for t in T for u in graft(t)})
    print('post-fold actual forward stage source ranks 3 and 5, all 17 low, 20 size-six, 28 eligible size-seven checks')


def check(A,b):
    @lru_cache(None)
    def v(t):return [prod(p,start=O)for p in zip(*(c(s)for s in t))] if t else [O]*20
    @lru_cache(None)
    def c(t):return [dot(g,v(t),Z) for g in A]
    @lru_cache(None)
    def f(t,j):
        return prod((sum((x*f(w,i)for i,x in enumerate(A[j])if x),Z)for w in t),start=O)
    T=[()];m=0
    for n in range(1,11):
        for t in T:assert dot(b,v(t),Z)==O/density(t),(n,name(t))
        m+=len(T);T=sorted({q for t in T for q in graft(t)})
    assert m==1205 and len(T)==1842
    W=[]
    for n in range(1,11):
        def rec(j,k,v):
            if k==0:yield v
            else:
                for l in range(j,len(W)):
                    t=W[l];u=size(t)
                    if u>k:break
                    yield from rec(l,k-u,v+(t,))
        nn=list(rec(0,n-1,()))
        for t in nn:
            assert sum((b[j]*f(t,j) for j in range(20)if b[j]),Z)==O/density(t)
        W.extend(nn)
    assert len(W)==1205
    for t in T:
        val=dot(b,v(t),Z)-O/density(t)
        if val:
            assert sum((b[j]*f(t,j)for j in range(20)if b[j]),Z)-O/density(t)==val
            print('two full independent rational order-ten audits 1205+1205; first true order-eleven failure',name(t))
            assert Q(8,10**6)<val<Q(9,10**6)
            print('actual reduced rational failure',val)
            return
    raise ValueError('no next failure')


if __name__=='__main__':
    A,b=literal(*reverse())
    physical_sources(A)
    check(A,b)
