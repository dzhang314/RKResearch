"""Shared-midpoint exact physical assembly and independent rooted recurrence."""
from core import *
from runpy import run_path
from math import prod
from functools import lru_cache
FP=RDIR/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(FP.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
F0,DF0,_=run_path(str(FP))['front']()
fcast=lambda x:Q(x.numerator,x.denominator)
F=[[fcast(x)for x in row]for row in F0]
DF=[[fcast(x)for x in row]for row in DF0]
def row_of(Df,x,slots,n):
    row=[Z]*n
    for j,v in zip(slots,Df,strict=True):row[j]=v
    return row
def assembly():
    old,D,local,mu,(A,B),_=source()
    n=18;slots=[0,1,2,3,4,10]
    old_y=[Z,a,b,O,O]
    sy=[p,p,a,b,1-b,1-a,O,Z]
    sw=[mu[3]/2,mu[3]/2,mu[1],mu[2],mu[4],mu[5],mu[6],mu[0]]
    R=[pad(v,n)for v in old[:5]*2]
    R.append(pad(A,n))
    R.append(row_of(B,p,slots,n))
    c=old_y*2+sy
    revw=[O]*5+[-O]*5+sw
    g=Q(1,11)
    for i,y in enumerate(sy[2:],2):
        v=row_of(Ifun(D,y),y,slots,n)
        if i==2:
            v[10]+=g;v[11]+=g
            v=add(v,row_of(Efun(D,p),p,slots,n),-2*g)
        R.append(v)
    assert len(R)==len(c)==n and coords(R)==c
    assert all(all(v==Z for v in row[i:])for i,row in enumerate(R))
    matches=[10+sy.index(y)for y in old_y]
    assert all(row[5+j]/revw[5+j]==row[k]/revw[k]for row in R for j,k in enumerate(matches))
    assert all(row[16]==row[17]==Z for row in R)
    # Exact whole-matrix reverse words, and original W4 source-isolation combo.
    U={():([O]*n,[O])}
    obs=slots+[11]
    for L in range(1,6):
        for w in product('LY',repeat=L):
            x,q=U[w[1:]]
            U[w]=([dt(v,x)for v in R],I(q)) if w[0]=='L' else ([y*z for y,z in zip(c,x,strict=True)],[Z]+q)
            x,q=U[w]
            if L<=4:assert [x[i]for i in obs]==local[w][0]
            if L<=3:
                assert x[10]+x[11]==2*ev(q,p) and all(x[i]==ev(q,c[i])for i in range(12,n))
            if L==4:assert all(x[i]==ev(q,c[i])for i in range(12,n))
    def sig(w):
        x,q=U[w];v=[x[i]for i in slots]
        return add(q,[dt(d,v)for d in D],-O)
    A0=('Y','Y','Y','Y');A1=('Y','Y','L','Y');G=('L','Y','Y','Y')
    u,v,w=map(sig,[A0,A1,G])
    ks=next((j,k)for j in range(5)for k in range(j+1,5)if u[j]*v[k]-u[k]*v[j]!=Z)
    f,g0=sol([[u[j],v[j]]for j in ks],[w[j]for j in ks])
    assert add(add(w,u,-f),v,-g0)==[Z]*5
    lc=[U[('L',*j)]for j in [G,A0,A1]]
    U5=add(add(lc[0][0],lc[1][0],-f),lc[2][0],-g0)
    P5=add(add(lc[0][1],lc[1][1],-f),lc[2][1],-g0)
    assert U5[12]-ev(P5,c[12])==Q(1,110)
    print('original fourth input with zero old decoder deficit but nonzero truly transmitted next primitive = 1/110',flush=True)
    # Signed transpose, with actual identical endpoint and old negative rows.
    X=[1-y for y in c]
    raw=list(F); weights=[Z]*9
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        z=[revw[j]*R[j][i]/revw[i]for j in js]
        fix=[ev(I(v),X[i])-dt(z,[ev(v,X[j])for j in js])for v in zip(*DF)]
        raw.append(fix+z);weights.append(revw[i])
    raw_i=lambda i:9+(n-1)-i
    aliases={raw_i(i+5):raw_i(j)for i,j in enumerate(matches)}
    aliases[raw_i(17)]=7;aliases[raw_i(16)]=0
    assert len(aliases)==7 and len(raw)==27
    phys=[];bw=[];where={}
    for i,row in enumerate(raw):
        assert len(row)==i
        u=[Z]*len(phys)
        for j,v in enumerate(row):u[where[j]]+=v
        if i in aliases:
            where[i]=where[aliases[i]]
            assert u==pad(phys[where[i]],len(u))
            bw[where[i]]+=weights[i]
        else:
            assert all(x!=u for x in map(lambda r:pad(r,len(u)),phys)),i
            where[i]=len(phys);phys.append(u);bw.append(weights[i])
    assert list(map(len,phys))==list(range(20))
    a0,b0=where[raw_i(10)],where[raw_i(11)]
    assert a0>b0 and phys[a0][b0]!=Z and (a0!=8 and b0!=8)
    print('literal 27→20, both original forward endpoint folds and all five actual old folds; midpoint rows separately transmit',flush=True)
    return phys,bw
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
@lru_cache(None)
def graft(t):
    S={tuple(sorted(t+((),)))}
    for j,x in enumerate(t):
        for y in graft(x):S.add(tuple(sorted(t[:j]+(y,)+t[j+1:])))
    return frozenset(S)
def name(t):return '['+''.join(map(name,t))+']'
def census(A,b):
    @lru_cache(None)
    def phi(t):return [O]*len(A)if not t else [prod(X)for X in zip(*(flow(u)for u in t),strict=True)]
    @lru_cache(None)
    def flow(t):
        p=phi(t)
        return [dt(row,p)for row in A]
    L=[()];c=0
    for n in range(1,11):
        for t in L:assert dt(b,phi(t))*fac(t)==O,(n,name(t))
        c+=len(L)
        L=sorted({t for u in L for t in graft(u)})
    assert c==1205 and len(L)==1842
    for t in L:
        val=dt(b,phi(t))*fac(t)-1
        if val!=Z:
            print('exact 1205 through size ten; first size11 failure',name(t),
                  K.to_sympy(val).evalf(14),flush=True)
            break
    else:raise AssertionError('no order-eleven defect')
if __name__=='__main__':
    census(*assembly())
