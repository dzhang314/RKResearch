"""Exact definitions of the G=0 resonant tableau; all enclosures outward."""
from rankproof import *
from front import V,profile
from itertools import product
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
def ints(f,x=O):return at(prim(f),x)
def checks(xs):return all(arb(t).contains(0)for t in xs)
def all_minus(xs,ys):return [x-y for x,y in zip(xs,ys,strict=True)]
def select(geo,verbose=True):
    y,lam,db,kap,q,GM,theta,T,dt=geo
    gg=[GM[i][j]for i,j in TAPS]
    W=[[w*at(K,x)*x**j for x,w in zip(y[:7],lam[:7])]for j in range(3)]
    raw=[dotm(w,GM)+[Z,Z,Z]for w in W]
    C=raw[0]
    A0=[dot(C,[at(f,x)for x in y])-ints(mul(F0,f))for f in [D0,D1,D2]]
    assert checks([A0[1]]) and nz(A0[0])and nz(A0[2])
    # All seven true lower defects, not assumed nominal if a target contains zero.
    for i in range(7):
        for f,d in zip([B,F,q],[db[i],kap*(y[i]-m)*db[i],Z]):
            assert checks([dot(GM[i],[at(f,x)for x in y[:7]])-ints(f,y[i])-d])
    P=[D0,D1,D2];sites=(8,4,7)
    YH=[[c/w-at(f,z)for c,w,z in zip(Q,lam,y)]for f,Q in zip(FP,raw)]
    ZH=[[dot(lam,[v*at(f,z)for z,v in zip(y,H)])for f in P]for H in YH]
    def bpr(j,k,mu,power):
        Y=[O if not power else z for z in y]
        A=ZH[j];B=ZH[k];u=YH[j];v=YH[k]
        return dot(lam,[y*x*z for y,x,z in zip(Y,u,v)])+sum(Y[i]*(-u[i]*b-v[i]*a+a*b*m)
                                                     for i,a,b,m in zip(sites,A,B,mu))
    H=ZH[0]
    mu2=-bpr(0,0,[Z]*3,1)/(m*H[2]*H[2])
    mu0=-bpr(0,0,[Z,O,mu2],0)/(H[0]*H[0])
    mu=[mu0,O,mu2]
    assert all(nz(x)for x in mu)
    assert checks(bpr(0,0,mu,j)for j in (0,1))
    rr=ints(B,m)*(dot(C[:7],all_minus(mv(GM,[at(D2,z)for z in y[:7]]),
            [ints(D2,z)for z in y[:7]]))+H[2]*ints(D2,m))+dot(C[:7],mv(GM,db))
    assert rat('.000002055')<rr<rat('.000002056')
    cr=[bpr(0,j,mu,0)for j in (1,2)]
    assert rat('.000064775')<cr[0]<rat('.000064776')and rat('.00006586')<cr[1]<rat('.000065861')
    if verbose:
        print('All true prime6 unary adjoints paid; final genuine double-unary residual',rr.str(14))
        print('Two separate true crossed residuals',*(v.str(12)for v in cr))
    return y,lam,TAPS,gg,mu
def inverse(A):
    return list(map(list,zip(*[solve(A,ax(i,len(A)))for i in range(len(A))])))
def old(yc):
    a,b=yc[:2]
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
    match={8:0,0:1,1:2,4:3,7:4}
    RR=[f+vec0(20-len(f))for f in R+R]
    for i,y in enumerate(yc):
        v=[ints(f,y)for f in D]+vec0(15)
        for (j,k),t in zip(Ts,c):
            if i!=j:continue
            v[10+k]+=t
            for l,p in enumerate(D):v[l]-=t*at(p,yc[k])
            if k in match:
                s=match[k];v[s]+=M[s]*t/lam[k];v[s+5]-=M[s]*t/lam[k]
        RR.append(v)
    assert checks(x for i,row in enumerate(RR)for x in row[i:])
    assert checks(all_minus(mvec(RR,[O]*20),Rc))
    assert all(row[j].is_zero()for row in RR for j in (17,18,19))
    assert checks(row[s+5]/rw[s+5]-row[10+i]/rw[10+i]for row in RR for i,s in match.items())
    raw=F[:];b=vec0(8)
    for i in range(19,-1,-1):
        J=list(range(19,i,-1))
        u=[RR[j][i]*rw[j]/rw[i]for j in J]
        v=[ints(f,xp[i])-dot(u,[at(f,xp[j])for j in J])for f in DF]
        raw.append(v+u);b.append(rw[i])
    fold={8:0,9:6,10:7}
    for j,i in match.items():fold[8+19-(i+5)]=8+19-(10+j)
    assert len(raw)==28 and len(fold)==8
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
    assert list(map(len,A))==list(range(20))
    assert which[7]==which[10]==which[18]
    assert checks([out[which[7]]-(lam[7]-M[4])]) and nz(out[which[7]])
    if verbose:print('28 raw rows to 20 distinct strict real rows by eight literal fusions including the paid midpoint.')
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
            assert defc
            i,t,d=defc[0]
            print('literal order',n,len(lev),'checks;',len(defc),'separated;',i,t,d.str(15))
            if n==12:
                assert len(defc)>=1978 and (i,t)==(41,'[[][][][][][[[][[][]]]]]')
                assert rat('.0000376949')<d<rat('.0000376950')
            if n==11:
                def family(t):
                    u=t;w=''
                    while hh:=[v for v in u if V.size(v)>=5]:
                        if len(hh)!=1:return False
                        z=hh[0];w='X'*(V.size(u)-V.size(z)-1)+w
                        if V.size(z)==7 and len(w)==3 and len(z)==1 and len(z[0])==1:
                            return V.size(z[0])==6 and V.size(z[0][0])==5
                        w='L'+w;u=z
                    return False
                assert len(defc)>=78 and (i,t)==(108,'[[][][][[[[][[][]]]]]]')
                assert rat('-.000148383')<d<rat('-.000148382')
                assert all(family(lev[i])for i,_,_ in defc)
                print('Every separated size-11 shape is a genuine double-unary case.')
        nC+=len(lev)
        if n<12:lev=sorted({v for t in lev for v in V.graft(t)})
    assert nC==7813
    print('All 7,813 ordinary trees independently evaluated. Exact order ten; no ordinary order-eleven claim.')
if __name__=='__main__':
    _,g=check();s=select(g);A,b=assemble(s);literal(A,b)
