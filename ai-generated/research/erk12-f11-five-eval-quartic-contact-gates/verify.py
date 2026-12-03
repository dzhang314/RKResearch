"""Exact quartic contact phase and the six fixed-geometry causal exclusions."""
from pathlib import Path
from hashlib import sha256
import os
import sys
from itertools import combinations
here=Path(__file__).resolve().parent
base=here.parent/"erk12-f11-dense-six-five-eval-actuation-order10"
if not base.exists():
    base=Path(os.environ["RK_RESEARCH_DIR"])/base.name
assert sha256((base/"construction.py").read_bytes()).hexdigest()==(here/"anchor.sha256").read_text().strip()
sys.path.insert(0,str(base))
from construction import *


def check(i=1,sign=-1,rhos="3/4",mesh=("1/20","3/20","1/4","2/5","1/2","3/5","19/20","1")):
    A,D,c=head(i,sign)
    rho=q(rhos)
    old=[rho*c[j]for j in (0,7,8,9,10)]
    raw=list(map(q,mesh))
    T=[O-x for x in raw]
    assert all(0 not in (a-b)for j,a in enumerate(old+raw)for b in (old+raw)[:j])
    nodes=old+raw
    w=[]
    for k,s in enumerate(nodes):
        F=pnodes(nodes[:k]+nodes[k+1:])
        w.append(div(prim(F,O),ev(F,s)))
    la=w[5:]
    assert all(0 not in u for u in w)
    K3=pnodes([old[k]for k in (0,3,4)])
    K5=pnodes(old)
    W=pmul(K3,[-O,O])
    G=[prim([Z]*p+W,O)for p in range(8)]
    y,_p,_m=solve([G[k:k+4]for k in range(4)],[-v for v in G[4:]])
    Q=pmul([-O,O],y+[O])
    assert len(_p)==4
    pp=[Z]*8;Nprime=[]
    for j,a in enumerate(raw):
        b=pnodes(raw[:j]+raw[j+1:])
        Nprime.append(ev(b,a))
        C=la[j]*ev(K5,a)*ev(Q,a)
        pp=[v+C*t for v,t in zip(pp,b,strict=True)]
    checkzero(pp[7]);checkzero(pp[6])
    pp=pp[:6]
    # Synthetic division by X-1.
    G=[Z]*5
    for i in reversed(range(5)):G[i]=pp[i+1]+(G[i+1] if i+1<len(G)else Z)
    checkzero(pp[0]+G[0])
    assert 0 not in G[-1]
    print("exact Q root at 1, leading-degree reduction verified by scalar moments")
    L=[]
    brackets=[("721/5000","7211/50000"),("16353/50000","8177/25000"),
              ("10341/25000","20683/50000"),("289/625","23121/50000")]
    for alo,ahi in brackets:
        lo,hi=fmpq(alo),fmpq(ahi)
        a,b=ev(G,arb(lo)),ev(G,arb(hi))
        assert 0 not in a and 0 not in b and (a>0)!=(b>0)
        saved=(str(lo),str(hi))
        for _ in range(420):
            md=(lo+hi)/2
            z=ev(G,arb(md))
            assert 0 not in z
            if (z>0)==(a>0):lo=md
            else:hi=md
        L.append(arb((lo+hi)/2,(hi-lo)/2))
        print("quartic isolate",*saved)
    assert len(L)==4
    bad=old[1:3]
    D=[[v/rho**j for v in r]for j,r in enumerate(D)]
    A=[[rho*v for v in r]for r in A]
    RR=[[prim(list(f),a)-u for f,u in zip(zip(*D),A[i]+[Z]*(11-i),strict=True)]
        for a,i in zip(bad,(7,8),strict=True)]
    L0=graft(7)
    @lru_cache(None)
    def phi(t):
        return [prod((dot(row,phi(v))for v in t),start=O)for row in A]
    assert rank_lower([[dot(r,phi(t))for r in RR]for t in L0[6]])==2
    H=[]
    for t in L0[7]:
        if any(size(u)>5 for u in t):continue
        h=[-dot(row,phi(t))for row in D]+[O*7/density(t)]
        for a in old:checkzero(ev(h,a))
        H.append(h)
    assert rank_lower(H)==2
    print("actual old primitive responses rank two; true safe size-seven rank two at all five sites")
    ndd=pnodes(raw)
    Cmm=[ev(K5,a)*v for a,v in zip(raw,Nprime,strict=True)]
    W0=[x*w for x,w in zip(T,la,strict=True)]
    for ids in combinations(range(4),2):
        P2=pnodes([L[j]for j in range(4)if j not in ids])
        P3=pnodes([O]+[L[j]for j in ids])
        delta=[div(ev(P3,x),d)for x,d in zip(raw,Cmm,strict=True)]
        a0=div(-la[6]*T[6]**2/2,delta[6]);delta=[v*a0 for v in delta]
        W1=[w*t*t/2+d for w,t,d in zip(la,T,delta,strict=True)]
        U=[]
        for a,w0 in zip(bad,w[1:3],strict=True):
            U.append([div(-w0*ev(ndd,a)*ev(P2,x),ev(P2,a)*(x-a)*v*r)
                      for x,v,r in zip(raw,la,Nprime,strict=True)])
        for k in range(6):
            for a,w0,u in zip(bad,w[1:3],U,strict=True):
                checkzero(dot(la,[x**k*y for x,y in zip(raw,u,strict=True)])-w0*a**k)
        C=[ev(K5,r)for r in raw]
        for j in range(4):checkzero(dot(delta,[a*x**j for a,x in zip(C,raw,strict=True)]))
        E=[]
        for a,u in zip(bad,U,strict=True):
            ell=pnodes([v for v in old if 0 not in v-a])
            vi=[div(ev(ell,x),ev(ell,a)) for x in raw]
            aa,bb,cc=[[x**j*v+a**j*w for x,v,w in zip(raw,u,vi,strict=True)]for j in range(3)]
            E.extend([aa,bb])
            for k in (aa,bb,cc):checkzero(dot(delta,k))
        rank=rank_lower([[a*x**i for a,x in zip(C,raw,strict=True)]for i in range(3)]+E)
        # Forced affine defects on the two true next rows.
        r1p=div(-la[6]*T[6]**3/3,delta[6])
        r1q=div(T[6]*W1[5]-la[5]*T[5]**3/3,delta[5])
        r2p=div(-la[6]*T[6]**3/6,delta[6])
        r2q=div(-la[5]*T[5]**3/6,delta[5])
        cf=lambda l,m,x:l+(m-l)*div(x-raw[6],raw[5]-raw[6])
        W2=[w*t**3/3+d*cf(r1p,r1q,x) for w,t,d,x in zip(la,T,delta,raw,strict=True)]
        R=[w*t**3/6+d*cf(r2p,r2q,x) for w,t,d,x in zip(la,T,delta,raw,strict=True)]
        r=(W2[4]-T[6]*W1[4]);u=div(r,la[5]*T[5]*(T[5]-T[6]))
        res=R[4]-W1[5]*u
        M=[dot(delta,[x**j/(l*np)for x,l,np in zip(raw,la,Nprime,strict=True)])for j in range(4)]
        hk=M[0]*M[2]-M[1]*M[1]
        assert rank==6 and 0 not in hk and 0 not in delta[5]
        assert abs(res)>q("0.00000001")
        positive=ids!=(2,3)
        assert (res>0) if positive else (res<0)
        print(ids,"regular moment rank, actual fourth-from-last residual",
              "positive" if positive else "negative")
    print("all six guarded real corrected-mark branches; exact fixed-mesh chronology veto")
    return L
if __name__=="__main__":
    check()
