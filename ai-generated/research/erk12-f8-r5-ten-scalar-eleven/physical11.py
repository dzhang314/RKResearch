"""Exact definitions of the G=0 resonant tableau; all enclosures outward."""
from proof11 import *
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
def ints(f,x):return at(prim(f),x)
def checks(xs):return all(arb(t).contains(0)for t in xs)
def all_minus(xs,ys):return [x-y for x,y in zip(xs,ys,strict=True)]
def select(geo,verbose=True):
    y,lam,C,dd,A2,G,div,qc,z0,z1=geo
    YH=(8,6,7);Ls=[D0,D1,D2]
    K=[c/w-at(F0,z)for c,w,z in zip(C,lam,y)]
    A=[dot(lam,[at(f,z)*k for z,k in zip(y,K)])for f in Ls]
    assert checks([A[1],A[2]-A2]) and nz(A[0]) and nz(A[2])
    def Bpr(Kg,Ag,mu,e):
        l=[O if e==0 else z for z in y]
        return dot(lam,[z*k*g for z,k,g in zip(l,K,Kg)])+sum(
            l[j]*(-K[j]*b-Kg[j]*a+u*a*b)for j,a,b,u in zip(YH,A,Ag,mu))
    mu2=-Bpr(K,A,[Z]*3,1)/(m*A[2]*A[2])
    mu0=-Bpr(K,A,[Z,O,mu2],0)/(A[0]*A[0])
    mu=[mu0,O,mu2]
    assert all(nz(x)for x in mu)
    assert checks(Bpr(K,A,mu,k)for k in (0,1))
    cross=[]
    for j in (1,2):
        c=[Z]*10
        for (i,k),a in zip(TAPS,G):
            zz=y[i];c[k]+=lam[i]*zz*(1-zz)*(2*zz-1)*zz**j*a
        kg=[z/w-at(FP[j],x)for z,w,x in zip(c,lam,y)]
        ag=[dot(lam,[at(f,u)*z for u,z in zip(y,kg)])for f in Ls]
        assert checks([ag[1]])
        cross.append(Bpr(kg,ag,mu,0))
    assert rat('-.000704738')<cross[0]<rat('-.000704737')
    assert rat('-.000415552')<cross[1]<rat('-.000415551')
    if verbose:
        print('Two separately unpaid actual order-12 crossed coefficients:',
                    *(q.str(12)for q in cross))
        print('Exact nonzero inverse old mass signs:',[1 if q>0 else -1 for q in mu])
    return y,lam,TAPS,G,mu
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
    match={8:0,1:1,2:2,6:3,7:4}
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
        if n<=11:
            assert not defc
            if n==11:
                amps=[sum(abs(a*z)*V.fac(t)for a,z in zip(b,phi(t))).upper()for t in lev]
                assert max(amps)<rat('1.4e5')
                print('Actual grade-11 interval amplification <1.4e5; midpoint not a proxy for stage rank.')
        else:
            assert len(defc)>=1978
            i,t,d=defc[0]
            assert (i,t)==(41,'[[][][][][][[[][[][]]]]]')
            assert rat('.00000401089')<d<rat('.00000401090')
            print('literal order',n,len(lev),'checks;',len(defc),'separated;',i,t,d.str(15))
        nC+=len(lev)
        if n<12:lev=sorted({v for t in lev for v in V.graft(t)})
    assert nC==7813
    print('All 7,813 ordinary trees independently evaluated. Equality proof through order eleven from the complete causal path classes.')
if __name__=='__main__':
    _,g=check();s=select(g);A,b=assemble(s);literal(A,b)
