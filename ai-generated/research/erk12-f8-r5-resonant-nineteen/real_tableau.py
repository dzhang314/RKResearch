"""Exact definitions of the G=0 resonant tableau; all enclosures outward."""
from exact import *
from front import V,profile
from itertools import combinations,product
from math import prod as treeprod
def vec0(n):return [Z]*n
def evs(f,xs):return [at(f,x)for x in xs]
def mvec(A,b):return [sum((x*y for x,y in zip(a,b)),Z)for a in A]
def basis(x):
    out=[]
    for i,u in enumerate(x):
        f=pl(x[:i]+x[i+1:]);d=at(f,u);assert nz(d)
        out.append([v/d for v in f])
    return out
def ints(f,x):return at(prim(f),x)
def checks(xs):return all(arb(t).contains(0)for t in xs)
def all_minus(xs,ys):return [x-y for x,y in zip(xs,ys,strict=True)]
def select(geo,verbose=True):
    d,ww,Cstar,A2,db=geo
    y=d+[r,m]; yc=y+[Z,O];lam=ww[1:8]+[ww[0],ww[-1]]
    Ts=[(i,j) for i in range(1,6)for j in range(i)]
    K0=[Z,-O,3*O,-2*O]
    HF=[[Z]*k+K0 for k in range(5)]
    WG=[[lam[i]*at(f,t)for i,t in enumerate(y)]for f in HF]
    Fg=[[Z]*j+B for j in range(4)]
    Ds=basis([Z,r,m]);D1=Ds[1]
    H=[[WG[k][i]*at(Fg[l],y[j])for i,j in Ts]for k,cap in enumerate((4,3,3,2,1))for l in range(cap)]
    R=[dot(WG[k],[ints(Fg[l],t)for t in y])for k,cap in enumerate((4,3,3,2,1))for l in range(cap)]
    H.append([WG[0][i]*at(D1,y[j])for i,j in Ts]);R.append(dot(WG[0],[ints(D1,t)for t in y]))
    assert len(H)==14
    dep=None
    for j in range(15):
        cols=[k for k in range(15)if k!=j]
        N=[[h[k]for k in cols]for h in H]
        try:u=solve(N,R)
        except AssertionError:continue
        dep=(j,cols,N,u);break
    assert dep is not None
    j,cols,N,u=dep
    du=solve(N,[-h[j]for h in H])
    u.insert(j,Z);du.insert(j,O)
    assert checks(all_minus(mvec(H,u),R))and checks(mvec(H,du))
    def C(c,k):
        return [sum((WG[k][i]*v for (i,j),v in zip(Ts,c)if j==l),Z)for l in range(7)]+[Z,Z]
    def defect(c,k):
        Cg=C(c,k)
        kf=[x/w-(ints(HF[k],O)-ints(HF[k],v))for x,w,v in zip(Cg,lam,yc)]
        Df=[dot(lam,[u*at(g,v) for u,v in zip(kf,yc)])for g in Ds]
        return kf,Df
    assert checks(all_minus(C(u,0),Cstar+[Z]*4)) and checks(C(du,0))
    kh,Ah=defect(u,0)
    assert checks([Ah[1],Ah[2]-A2]) and nz(Ah[0]) and nz(Ah[2])
    hsites=(7,5,6)
    def crossed(kf,Af,kg,Ag,mu,pow=0):
        X=[v**pow if pow else O for v in yc]
        t=dot(lam,[q*x*y for q,x,y in zip(X,kf,kg)])
        return t+sum((X[i]*(-kf[i]*b-kg[i]*a+a*b*c) for i,a,b,c in zip(hsites,Af,Ag,mu)),Z)
    mu2=-crossed(kh,Ah,kh,Ah,[Z]*3,1)/(m*Ah[2]*Ah[2])
    mu0=-crossed(kh,Ah,kh,Ah,[Z,O,mu2])/(Ah[0]*Ah[0])
    mu=[mu0,O,mu2]
    assert all(nz(a)for a in mu)
    assert checks([crossed(kh,Ah,kh,Ah,mu,k)for k in (0,1)])
    c0=[crossed(kh,Ah,*defect(u,k),mu)for k in (1,2)]
    dc=[crossed(kh,Ah,*defect([a+b for a,b in zip(u,du)],k),mu)-v for k,v in zip((1,2),c0)]
    k=next(i for i,s in enumerate(dc)if nz(s))
    theta=-c0[k]/dc[k]
    c=[a+theta*b for a,b in zip(u,du)]
    new=[crossed(kh,Ah,*defect(c,k),mu)for k in (1,2)]
    assert not nz(new[k]) and nz(new[1-k])
    if verbose:
        print('Rank14 on 15 effective taps; true crossed basis',k+1,'paid; remaining residual',new[1-k].str(12))
        print('Exact nonzero real inverse old mass signs:',[1 if a>0 else -1 for a in mu])
    return (yc,lam,Ts,c,mu)
def inverse(A):
    return list(map(list,zip(*[solve(A,ax(i,len(A)))for i in range(len(A))])))
def old(yc):
    a,b=yc[1:3]
    p=r*r*(3*b-2*r)/(6*a*(b-a));q=r*r*(2*r-3*a)/(6*b*(b-a))
    assert all(nz(v)for v in (a,b,b-a,p,q))
    e2=-a*a/2;e3=-p*e2/q;v=(e3+b*b/2)/a
    R=[[],[a],[b-v,v],[r-p-q,p,q]]
    D4=inverse([[O,v,v*v,d]for v,d in zip([Z,a,b,r],[Z,e2,e3,Z])])[:3]
    R.append([ints(w,m)for w in zip(*D4)])
    K=[Z,a,b,r,m]
    D0,D1,D2=basis([Z,r,m]);D=[D0,[Z]*3,[Z]*3,D1,D2]
    assert checks(all_minus(mvec(R,[O]*5),K))
    L={():([O]*5,[O])}
    for d in (1,2,3):
        for w in product('LY',repeat=d):
            s,v=L[w[1:]]
            L[w]=([a*b for a,b in zip(s,K)],[Z]+v) if w[0]=='Y'else(mvec(R,s),prim(v))
            s,v=L[w];q=mvec(list(zip(*D)),s)
            if d<3:assert checks(all_minus(q,v+vec0(3-len(v))))
            else:assert checks([at(v,x)-at(q,x)for x in (Z,r,m)])
    return R,D,K
def assemble(selection,verbose=True):
    yc,lam,Ts,c,mu=selection
    R,D,oc=old(yc)
    F,DF,_=profile(None)
    F=[list(map(rat,f))for f in F]; DF=[list(map(rat,f))for f in DF]
    DF=list(zip(*DF))
    M=[1/mu[0],O,O,1/mu[1],1/mu[2]]
    assert all(nz(v)for v in M)
    rw=M+[-u for u in M]+lam
    Rc=oc+oc+yc;xp=[O-u for u in Rc]
    match={7:0,1:1,2:2,5:3,6:4}
    RR=[f+vec0(19-len(f))for f in R+R]
    for i,y in enumerate(yc):
        v=[ints(f,y)for f in D]+vec0(14)
        for (j,k),t in zip(Ts,c):
            if i!=j:continue
            v[10+k]+=t
            for l,p in enumerate(D):v[l]-=t*at(p,yc[k])
            if k in match:
                s=match[k];v[s]+=M[s]*t/lam[k];v[s+5]-=M[s]*t/lam[k]
        RR.append(v)
    assert checks(x for i,row in enumerate(RR)for x in row[i:])
    assert all(row[j].is_zero()for row in RR for j in (16,17,18))
    assert checks(all_minus(mvec(RR,[O]*19),Rc))
    assert checks(row[s+5]/rw[s+5]-row[10+i]/rw[10+i]for row in RR for i,s in match.items())
    raw=F[:];b=vec0(8)
    for i in range(18,-1,-1):
        J=list(range(18,i,-1))
        u=[RR[j][i]*rw[j]/rw[i]for j in J]
        v=[ints(f,xp[i])-dot(u,[at(f,xp[j])for j in J])for f in DF]
        raw.append(v+u);b.append(rw[i])
    assert checks(all_minus([ints(f,m)for f in DF],F[7]+[Z]))
    fold={8:0,9:6,10:7}
    for j,i in match.items():fold[8+18-(i+5)]=8+18-(10+j)
    assert len(raw)==27 and len(fold)==8
    A=[];out=[];which=[]
    for i,row in enumerate(raw):
        u=vec0(len(A))
        for j,t in enumerate(row):u[which[j]]+=t
        if i in fold:
            k=which[fold[i]]
            assert checks(all_minus(u,A[k]+vec0(len(u)-len(A[k]))))
            out[k]+=b[i]
        else:
            assert all(any(nz(a-b)for a,b in zip(u,w+vec0(len(u)-len(w))))for w in A)
            k=len(A);A.append(u);out.append(b[i])
        which.append(k)
    assert list(map(len,A))==list(range(19))
    assert which[7]==which[10]==which[17]
    assert checks([out[which[7]]-(lam[6]-M[4])])
    assert nz(out[which[7]])
    if verbose:print('27 raw rows to 19 distinct strict real rows by eight literal fusions including the midpoint.')
    return A,out
def literal(A,b):
    from functools import lru_cache
    @lru_cache(None)
    def phi(t):
        if not t:return [O]*len(A)
        return [treeprod(v,start=O)for v in zip(*(flow(s)for s in t))]
    @lru_cache(None)
    def flow(t):return mvec(A,phi(t))
    def defect(t):return V.fac(t)*dot(b,phi(t))-1
    t5=V.levels[4]
    t6=[t for t in V.levels[5]if max(map(V.size,t))<=4]
    assert checks(defect((u,v))for u in t5 for v in t5)
    assert checks(defect((u,v,()))for u in t5 for v in t5)
    mixed=[defect((u,v))for u in t5 for v in t6]
    print('Both literal size5 square families checked; strictly separated mixed reads',sum(map(nz,mixed)))
    lev=[()];nC=0;fmt=lambda t:'['+''.join(map(fmt,t))+']'
    for n in range(1,13):
        defc=[(i,fmt(t),defect(t))for i,t in enumerate(lev)if nz(defect(t))]
        if n<=10:assert not defc
        else:
            assert len(defc)>=(470 if n==11 else 1978)
            i,t,d=defc[0]
            if n==11:
                assert (i,t)==(41,'[[][][][][[[][[][]]]]]')
                assert rat('-.000021720')<d<rat('-.000021719')
            print('literal order',n,len(lev),'checks;',len(defc),'separated;',i,t,d.str(15))
        nC+=len(lev)
        if n<12:lev=sorted({v for t in lev for v in V.graft(t)})
    assert nC==7813
    print('All 7,813 ordinary trees independently evaluated. Equality proof only through order ten.')
if __name__=='__main__':
    _,g=check();s=select(g);A,b=assemble(s);literal(A,b)
