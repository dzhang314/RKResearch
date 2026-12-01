"""Independent literal tableau assembly and exact ordinary rooted census."""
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

def embed(xs,js,n):
    row=[Z]*n
    for j,x in zip(js,xs,strict=True):row[j]=x
    return row

def assembly():
    L,D,local,mu=canonical()
    n=16;slots=[0,1,2,3,8,9]
    old_y=[Z,a,b,p]
    sy=[p,O,a,b,ys[3],ys[5],ys[6],Z]
    sw=[mu[ys.index(y)]for y in sy]
    R=[pad(v,n)for v in L[:4]*2]
    R.append(embed(L[4],slots[:4],n))
    R.append(embed(L[5],slots[:5],n))
    R.extend(embed(Ifun(D,y),slots,n)for y in sy[2:])
    c=old_y*2+sy
    revw=[O]*4+[-O]*4+sw
    matches=[8+sy.index(y)for y in old_y]
    for i,row in enumerate(R[8:],8):
        for j,k in enumerate(matches):
            rr=row[k]/revw[k]
            row[j]+=rr
            row[4+j]-=rr
    assert len(R)==len(c)==n and coords(R)==c
    assert all(all(v==Z for v in row[i:])for i,row in enumerate(R))
    assert all(row[4+j]/revw[4+j]==row[k]/revw[k]for row in R for j,k in enumerate(matches))
    assert all(row[15]==Z for row in R)
    assert all(R[i][9]!=Z for i in range(10,15))
    assert R[9][8]!=Z
    # Compute actual whole-matrix reverse words, not just model polynomial data.
    U={():([O]*n,[O])}
    last_receivers=list(range(10,16))
    for ell0 in range(1,6):
        for word in product('LY',repeat=ell0):
            x,q=U[word[1:]]
            U[word]=([dt(v,x)for v in R],I(q)) if word[0]=='L' else ([y*z for y,z in zip(c,x,strict=True)],[Z]+q)
            x,q=U[word]
            assert x[:4]==x[4:8]
            if ell0<=4:
                assert [x[i]for i in slots]==local[word][0]
                assert x[8]==ev(q,p)
                assert all(x[i]==ev(q,c[i])for i in last_receivers)
    ea=U[('L','Y')][0][9]-Q(1,2)
    assert ea!=Z
    assert all(ev(I([d[5] for d in D]),c[i])==R[i][9]for i in range(10,15))
    # Genuine distinct fourth responses and their first live primitive actions.
    ww=[('Y','Y','Y','Y'),('Y','Y','L','Y')]
    sig=[]
    for word in ww:
        x,q=U[word];v=[x[i]for i in slots]
        sig.append(add(q,[dt(d,v)for d in D],-O))
    sig[1]=add(sig[1],sig[0],-Q(1,2))
    assert sig[0][4]==O and sig[1][4]==Z and sig[1]!=[Z]*5
    epp=[ev(I(q),p)for q in sig]
    ett=[ev(I(q),a)for q in sig]
    assert epp[0]*ett[1]-epp[1]*ett[0]!=Z
    print('actual full reverse words through four: old twins equal, every scalar live row truthful, origin rough with five truly nonzero outward reads',flush=True)
    print('the two actual leading-clock fourth excesses have independent true first and second live primitive values',flush=True)
    # Signed transpose, followed ONLY by verified equal physical primal rows.
    X=[1-y for y in c]
    raw=list(F); weights=[Z]*9
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        z=[revw[j]*R[j][i]/revw[i]for j in js]
        fix=[ev(I(v),X[i])-dt(z,[ev(v,X[j])for j in js])for v in zip(*DF)]
        raw.append(fix+z);weights.append(revw[i])
    raw_i=lambda i:9+(n-1)-i
    aliases={raw_i(i+4):raw_i(j)for i,j in enumerate(matches)}
    aliases[raw_i(15)]=7
    assert len(aliases)==5 and len(raw)==25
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
    A,B=where[raw_i(8)],where[raw_i(9)]
    assert A>B>8 and phys[A][B]!=Z and sum(phys[B],Z)==Z
    assert bw[A]==sw[0]-O and bw[B]==sw[1]
    print('literal 25→20: four matching old negative rows and one actual forward endpoint fold; both paid old-and-scalar receivers retained separately',flush=True)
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
    L=[()];cnt=0
    for n in range(1,11):
        for t in L:assert dt(b,phi(t))*fac(t)==O,(n,name(t))
        cnt+=len(L)
        L=sorted({t for u in L for t in graft(u)})
    assert cnt==1205 and len(L)==1842
    for t in L:
        val=dt(b,phi(t))*fac(t)-1
        if val!=Z:
            print('exact 1205 through size ten; first size11 failure',name(t),
                  K.to_sympy(val).evalf(14),flush=True)
            break
    else:raise AssertionError('no order-eleven defect')

if __name__=='__main__':
    census(*assembly())
