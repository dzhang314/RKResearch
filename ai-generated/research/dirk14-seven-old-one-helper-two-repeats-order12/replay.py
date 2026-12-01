"""Exact literal continuation through order twelve at the same eleven scalar sites."""
from importlib.util import spec_from_file_location,module_from_spec
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent
def load(name,path):
    spec=spec_from_file_location(name,path)
    m=module_from_spec(spec);spec.loader.exec_module(m);return m
f=load("old_order11_literals",HERE.parent/"dirk14-seven-old-one-helper-two-repeats-order11"/"replay.py")
E,Z,O,g,q,sm,dot,ev,I,J,Jc,lag,solve,rank,push,prod,pmul,sig,js=(getattr(f,s) for s in
    "E Z O g q sm dot ev I J Jc lag solve rank push prod pmul sig js".split())

def build_raw():
    N0,c,X,w,bw,D0,Wv=f.build_raw()
    U=[2*x-O for x in X]
    D2=D0[2]
    y,z,u=X[11],X[10],X[9]
    dy=D2[11]
    assert dy==w[11]*y**3/6
    hy, hz = y*dy/2, -w[10]*y*y*z**3/(36*(y-z))
    lam=3*(y-z)*(2*y-z)/y**2
    eta=(3-lam)*y/2
    assert y and y-z and z and hz and lam
    p=6*y*(y-z)*(y-u)/y**3-lam
    assert p
    hu=(u**3*(2*z-u)/12)/p

    scalar=sorted(set(U[1:]+[O]),key=lambda x:str(x))
    assert len(scalar)==11
    def slope(t,nodes):
        r=O
        for x in nodes:
            if t!=x:r*=t-x
        assert r
        return r
    ds={t:slope(t,scalar)for t in scalar}
    kap={U[i]:w[i]*ds[U[i]]for i in range(3,10)}
    assert all(kap.values())

    W0=prod(([-O,Z,O],[-U[1],O],[-U[2],O]))
    W=[[Z]*i+W0 for i in range(3)]
    ker=prod((W0,[-U[3],O],[-U[4],O]))
    assert all(not ev(ker,U[i])for i in (1,2,3,4))
    out=[4,5,6,7,8,9,10,12]
    L8=[U[i]for i in out]
    L7=L8[1:]
    S7=lag(L7)
    fq=[I(pmul(ca,J(ker)))for ca in S7]
    A=[[U[9]**i for i in range(3)],
       [sm(fq[j-5]*U[j]**i/kap[U[j]] for j in range(5,10))for i in range(3)]]
    targets=[hu*kap[U[9]],-fq[5]*hz/w[10]]
    assert rank(A)==2
    co=None
    for jj in combinations(range(3),2):
        if rank([[p[j]for j in jj]for p in A])!=2:continue
        miss=next(j for j in range(3)if j not in jj)
        for a in (Z,O,-O):
            r=[Z]*3;r[miss]=a
            for k,v in zip(jj,solve([[p[j]for j in jj]for p in A],
                                     [v-a*p[miss]for p,v in zip(A,targets)])):
                r[k]=v
            h=[Z,Z,Z,*[ev(r,U[j])/ds[U[j]]for j in range(3,10)],hz,hy,Z]
            h[1]=ev(r,U[1])/ds[U[1]]-hy
            h[2]=ev(r,U[2])/ds[U[2]]-hz
            rv=[h[j]/w[j]for j in out]
            t=[O/slope(U[j],L8)for j in out]
            pivot=dot(rv,t)
            if pivot:
                co,hstar,rat,top,mu,pick=r,h,rv,t,pivot,(jj,a)
                break
        if co is not None:break
    assert co is not None and pick==((0,1),Z)
    assert hstar[9]==w[9]*hu and hstar[10]==hz and hstar[11]==hy
    print("Exact tail contacts at the last singleton and penultimate proper row; independent rank-two cofactor fit and nonzero marked output pivot.",flush=True)
    for i in range(6):
        assert not dot(hstar,[Z,*[ev([-O,Z,O],u0)*u0**i for u0 in U[1:]]])
    assert not dot(rat,[Z,*fq])

    M=[[Z]*(i+1)for i in range(13)]
    maps=[]
    for qq in W:
        F=[Z,*[I(pmul(card,J(qq)))for card in S7]]
        eps=-dot(rat,F)/mu
        maps.append([a+eps*t for a,t in zip(F,top)])
    for n,i in enumerate(out):
        columns=list(range(3,min(i+1,6)))
        S=[[v[j]for j in columns]for v in Wv]
        goal=[r[n]for r in maps]
        taps=solve(S[:len(columns)],goal[:len(columns)])
        assert [dot(a,taps)for a in S]==goal
        for j,x in zip(columns,taps):M[i][j]=x
    for j in range(3,12):M[11][j]=w[11]*hstar[j]/dy

    D3=[lam*h+eta*d for h,d in zip(hstar,D2)]
    targets=[None,None,D2,D3]
    keep=[8,9,10,12]
    V=[[X[j]**k for j in keep]for k in range(4)]
    for j in range(3,13):
        dx=solve(V,[w[j]*X[j]**(k+1)/(k+1)+(targets[k][j]if k>=2 else Z)
                    -sm(M[i][j]*X[i]**k for i in range(j,13)) for k in range(4)])
        for i,v in zip(keep,dx):
            if i<j:assert not v
            else:M[i][j]+=v
    N=[[Z]*(j+1)for j in range(13)]
    S=list(map(list,zip(*map(sig,c))))
    core=[s[:3]for s in S]
    assert rank(core)==3
    N[1]=N0[1][:]
    for i in range(2,13):
        N[i][3:]=[x/w[i]for x in M[i][3:]]
        N[i][:3]=solve(core,[a-dot(N[i][3:],r[3:i+1])for a,r in zip(js(c[i]),S)])
    for i in range(1,13):assert [dot(N[i],r)for r in S]==js(c[i])
    D=[]
    for k in range(7):
        R=[a-wi*xi**(k+1)/(k+1)for a,wi,xi in
           zip(push(N,[wi*xi**k for wi,xi in zip(w,X)]),w,X)]
        D.append(R)
        assert all(not dot(R,v)for v in S+Wv)
    assert not any(D[0]+D[1]) and D[2]==D2 and D[3]==D3
    assert push(N,D2)==hstar
    assert all(not dot(push(N,hstar),v)for v in S+Wv)
    assert all(not dot(push(N,D3),v)for v in S+Wv)
    assert all(not dot(N[11],v)for v in Wv)
    assert dot(N[10],Wv[0])-dot(N[2],Wv[0])
    print("Literal pointwise D0=D1=0, unchanged vertical D2, exact H=N^T D2 and actual D3 tie; H kills BP5, helper, and true unary Z8 sources.",flush=True)
    print("Exact H cofactor coefficients (R0,R1) =",co[:2],flush=True)
    return N,c,X,w,bw,D,hstar,lam,eta

def literal():
    o=load("old_p4",HERE.parent/"dirk14-seven-old-two-proper-repeats-p4"/"replay.py")
    co,_,A,D0=o.named()
    def cv(x):
        p=[f.fmpq(str(v))for v in reversed(x.to_list())]+[f.fmpq(0)]*2
        return E(p[0],0,p[1],0)
    N,cn,X,w,bw,D,H,lam,eta=build_raw()
    d0=[[cv(p.get((k,),o.Z))for k in range(5)]for j in range(7)
        for p in [D0([o.O if i==j else o.Z for i in range(7)])]]
    eo=[[ev(p,x)for x in cn]for p in d0]
    A=[list(map(cv,r))for r in A]+[[Jc(p,x)-dot(r,e)for p,e in zip(d0,eo)]+r
                                  for x,r in zip(cn,N)]
    c=[*map(cv,co),*cn]
    b=[bw[0],Z,Z,Z,Z,Z,bw[1],*w]
    assert len(c)==len(b)==len(A)==20 and all(len(r)==i+1 for i,r in enumerate(A))
    assert [sm(r)for r in A]==c and A[0]==[Z]
    assert b[7]==Z and all(b[8:]) and c[8]==c[18] and c[9]==c[17]
    assert all(dot(b,[x**j for x in c])==q(1,j+1)for j in range(14))
    for j in range(7):
        v=[a-bi*x**(j+1)/(j+1)for a,bi,x in
           zip(push(A,[bi*(O-x)**j for bi,x in zip(b,c)]),b,[(O-x)for x in c])]
        assert v==[-dot(e,D[j])for e in eo]+D[j]
    tree,sz=o.trees(13)
    assert sum(map(len,tree[:13]))==7813 and len(tree[13])==12486
    F={():Fraction(1)};v={():[O]*20};acts={():c};fails={};first=None
    for k in range(1,14):
        for t in tree[k]:
            if t:
                p=Fraction(1);u=[O]*20
                for st in t:
                    p*=F[st]/sz[st]
                    if st not in acts:acts[st]=[dot(r,v[st])for r in A]
                    u=[a*h for a,h in zip(u,acts[st])]
                F[t]=p;v[t]=u
            amp=q(F[t].numerator,F[t].denominator)
            diff=dot(b,v[t])-amp/k
            if diff:
                fails[k]=fails.get(k,0)+1
                if first is None:first=k,t,diff
            if k<=9:
                dec=[dot(v[t][:7],[p[j]for p in d0])for j in range(5)]
                zz=[a-ev(dec,u)for a,u in zip(v[t][7:],cn)]
                assert not dot(D[2],zz)
                if k<=8:
                    assert not dot(H,zz) and not dot(D[3],zz)
    assert list(fails)==[13],fails
    assert first is not None and first[:2]==(13,((),(),(),(),tuple([()]*7))),first
    assert first[2]==-q(513269,748197777600)
    for t in tree[7]:
        for j in range(7):
            assert dot(b,[a*x**j for a,x in zip(acts[t],c)])==q(F[t].numerator,7*(j+8)*F[t].denominator)
    print("20 literal stages, seven original adjoint lifts, all 7813 ordinary rooted conditions through twelve, and all 336 retained high clock pads.",flush=True)
    print("Strict first order-13 failure: four leaves plus size-eight bush; total failures =",fails[13],flush=True)
    print("Exact order-13 defect in [1,g,sqrt(15),g*sqrt(15)] =",first[2],flush=True)
    return A,b,c
if __name__=='__main__':
    literal()
