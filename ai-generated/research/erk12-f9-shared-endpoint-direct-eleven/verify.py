"""Exact order-11 search and literal replay with an actual paid cubic coefficient tap."""
from old import *
from physical import F,DF,embed,size,fac,graft,name,prod,lru_cache

def gauss(A,B):
    U=[list(r)+[b]for r,b in zip(A,B,strict=True)]
    n=len(A[0]);k=0;piv=[]
    for j in range(n):
        h=next((i for i in range(k,len(U))if U[i][j]!=Z),None)
        if h is None:continue
        U[k],U[h]=U[h],U[k]
        U[k]=s(U[k],O/U[k][j])
        for i in range(len(U)):
            if i!=k:U[i]=add(U[i],U[k],-U[i][j])
        piv.append(j);k+=1
        if k==len(U):break
    assert all(r[-1]==Z for r in U[k:])
    t=[Z]*n
    for j,r in zip(piv,U):t[j]=r[-1]
    assert all(dt(u,t)==v for u,v in zip(A,B,strict=True))
    return len(piv),t

def assembly():
    L,D,W,V,mu=rank3(O)
    n=16;old=[Z,a,b,p];sy=[p,O,a,b,ys[3],ys[5],ys[6],Z]
    sw=[mu[ys.index(y)]for y in sy]
    si=[0,2,3,4,5,6]
    live=[sy[j]for j in si]
    w=[sw[j]for j in si];xx=[1-y for y in live]
    K0=lambda x:x*(x-1)*(2*x-1)
    z=[Z]+[O/(w[j]*K0(xx[j])*ev(nd(xx[k]for k in range(1,6)if j!=k),xx[j]))
           for j in range(1,6)]
    z=s(z,Q(1,50)/z[1])
    assert all(v!=Z for v in z[1:]) and z[0]==Z
    assert all(sum((wj*K0(x)*x**k*zz for wj,x,zz in zip(w,xx,z,strict=True)),Z)==Z for k in range(4))
    H=[[ww*K0(x)*(2*x-1)**j for ww,x in zip(w,xx,strict=True)]for j in (0,2)]
    pairs=[(i,j)for i in range(1,6)for j in range(1,i)]
    m=lambda word:W[word[1:]][1][3] if word[0]=='L' else Z
    U=[];rhs=[]
    for word,f in V.items():
        fixed=[ev(f,y)+zz*m(word)for y,zz in zip(live,z,strict=True)]
        for h in H:
            U.append([h[i]*fixed[j]for i,j in pairs])
            rhs.append(dt(h,[ev(I(f),y)for y in live]))
    rr,g=gauss(U,rhs)
    assert rr==6
    Ga=[[Z]*6 for _ in range(6)]
    for (i,j),v in zip(pairs,g,strict=True):Ga[i][j]=v
    R=[pad(v,n)for v in L[:4]*2]
    R.append(embed(L[4],[0,1,2,3],n))
    R.append(embed(L[5],[0,1,2,3,8],n))
    slots=[0,1,2,3,8,9]
    for j in range(1,6):
        y=live[j]
        ol=add(Ifun(D,y),D[3],z[j])
        for k in range(1,j): ol=add(ol,Efun(D,live[k]),-Ga[j][k])
        row=embed(ol,slots,n)
        for k in range(1,j):row[8+si[k]]+=Ga[j][k]
        R.append(row)
    R.append([Z]*n)
    c=old*2+sy
    revw=[O]*4+[-O]*4+sw
    matches=[8+sy.index(y)for y in old]
    for row in R[8:]:
        for j,k in enumerate(matches):
            t=row[k]/revw[k]
            row[j]+=t
            row[4+j]-=t
    assert coords(R)==c and all(all(v==Z for v in row[i:])for i,row in enumerate(R))
    assert all(row[4+j]/revw[4+j]==row[k]/revw[k]for row in R for j,k in enumerate(matches))
    assert all(row[15]==Z for row in R) and any(row[9]!=Z for row in R)
    bulk={():([O]*n,[O])}
    for k in range(1,6):
        for word in product('LY',repeat=k):
            x,f=bulk[word[1:]]
            bulk[word]=([dt(row,x)for row in R],I(f)) if word[0]=='L' else ([u*v for u,v in zip(c,x,strict=True)],[Z]+f)
            x,f=bulk[word]
            assert x[:4]==x[4:8]
            if k<=4:
                assert [x[i]for i in slots]==W[word][0]
                if k<=3:assert [x[8+j]for j in si]==[ev(f,y)for y in live]
                else:assert [x[8+j]-ev(f,y)for j,y in zip(si,live,strict=True)]==s(z,m(word))
            if k==5 and word[0]=='L':
                sub=word[1:]
                olderr=V[sub]
                expect=add(add([dt(row,[ev(olderr,y)+zz*m(sub)for y,zz in zip(live,z,strict=True)]) for row in Ga],
                               [ev(I(olderr),y)for y in live],-O),z,dt(D[3],W[sub][0]))
                actual=[x[8+j]-ev(f,y)for j,y in zip(si,live,strict=True)]
                assert actual==expect
                assert all(dt(h,actual)==Z for h in H)
    assert bulk[('L','Y','Y','Y')][0][10]-live[1]**4/4==Q(1,50)
    print('actual six-dimensional affine depth-four solve, 16/16 live word payments and physical raw fourth difference 1/50',flush=True)
    X=[1-y for y in c]
    raw=list(F);weights=[Z]*9
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1))
        tail=[revw[j]*R[j][i]/revw[i]for j in js]
        head=[ev(I(v),X[i])-dt(tail,[ev(v,X[j])for j in js])for v in zip(*DF)]
        raw.append(head+tail);weights.append(revw[i])
    raw_i=lambda i:9+n-1-i
    aliases={raw_i(i+4):raw_i(j)for i,j in enumerate(matches)}
    aliases[raw_i(15)]=7
    phys=[];bw=[];where={}
    assert len(aliases)==5
    for i,row in enumerate(raw):
        assert len(row)==i
        u=[Z]*len(phys)
        for j,v in enumerate(row):u[where[j]]+=v
        if i in aliases:
            where[i]=where[aliases[i]]
            assert u==pad(phys[where[i]],len(u))
            bw[where[i]]+=weights[i]
        else:
            assert all(u!=pad(row,len(u))for row in phys)
            where[i]=len(phys);phys.append(u);bw.append(weights[i])
    assert list(map(len,phys))==list(range(20))
    print('five genuine physical fusions, 20 distinct strict primal rows',flush=True)
    return phys,bw

def census(A,b):
    @lru_cache(None)
    def phi(t):return [O]*len(A)if not t else [prod(X)for X in zip(*(flow(u)for u in t),strict=True)]
    @lru_cache(None)
    def flow(t):
        P=phi(t)
        return [dt(r,P)for r in A]
    LL=[()];cnt=0
    for n in range(1,12):
        for t in LL:assert fac(t)*dt(b,phi(t))==O,(n,name(t))
        cnt+=len(LL)
        LL=sorted({t for u in LL for t in graft(u)})
        print('exact rooted count through',n,cnt,flush=True)
    assert cnt==3047 and len(LL)==4766
    for t in LL:
        df=fac(t)*dt(b,phi(t))-O
        if df!=Z:
            print('first true size12 failure',name(t),K.to_sympy(df).evalf(13),flush=True)
            break
    else:raise AssertionError('no size-12 defect')
if __name__=='__main__':
    census(*assembly())
