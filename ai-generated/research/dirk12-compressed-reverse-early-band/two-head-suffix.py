#!/usr/bin/env python3
"""Actual weighted two-head/eight-body K solver and full physical merge."""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from collections import Counter
from math import gcd,lcm,prod,factorial
from pathlib import Path
from runpy import run_path
import argparse,json,sys
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
import early5 as E
R=run_path(str(Path(__file__).with_name('twelve-mixed-heads.py')))
poly,ymom,paid,unpaid,val,cards,prim,dot=map(R.get,('poly','ymom','paid','unpaid','val','cards','prim','dot'))

def exact(M,b,ker=True):
    m,n=len(b),len(M[0]); assert len(M)==m
    if n==0:return ([],[]) if not any(b) else None
    ints=[];q=[]
    for r,t in zip(M,b,strict=True):
        d=lcm(*(Q(v).denominator for v in (*r,t)));h=[int(p*d) for p in r];tv=int(t*d)
        g=gcd(*h,tv) or 1;ints.append([p//g for p in h]);q.append(tv//g)
    D,S,T=smith_normal_decomp(DomainMatrix.from_list(ints,ZZ))
    d=D.to_list(); v=S.to_list(); A=T.to_list()
    nu=[dot(w,q) for w in v];h=[]
    for i in range(m):
        a=int(d[i][i]) if i<n else 0
        if not a:
            if nu[i]:return (None,('rational',i))
            break
        t=Q(int(nu[i]),a)
        if not paid(t):return (None,('unpaid',i,unpaid(t.denominator)))
        h.append(t)
    k=len(h)
    if any(nu[k:]):return (None,('rational',k))
    x=[dot(row[:k],h) for row in A]
    assert [dot(r,x) for r in M]==b and all(paid(v) for v in x)
    ks=[[row[j] for row in A] for j in range(k,n)] if ker else []
    assert all(not dot(r,v) for r in M for v in ks)
    return x,ks

def weighted(points):return dict(zip(points,(prim(f,Q(1)) for f in cards(points)),strict=True))

def allA(A,v):return [dot(a,v) for a in A]
def rowblock(mesh):
    m=mesh['m'];B=tuple(Q(q,m) for q in mesh['body']);H=tuple(Q(q,m) for q in mesh['heads']); f=Q(mesh['first'],m)
    x=(Q(1),*H,*B); y=tuple(1-v for v in x); full=(Q(0),*x)
    W=weighted(full); Delta={Q(int(t),m):Q(v) for t,v in mesh['delta'].items()} if 'delta' in mesh else {t:-ymom((Q(0),*P),3)/(6*t) for t,P in zip(B,cards(B),strict=True)}
    hcount=1+len(H)
    w=[W[t] for t in x]; delta=[Delta.get(t,Q(0)) for t in x]
    if not all(paid(t) for t in (*w,W[Q(0)],*delta)):return None,'raw scores or offsets unpaid'
    assert all(sum(a*t**i for t,a in W.items())==Q(1,i+1) for i in range(12))
    assert all(sum(a*t**i for t,a in Delta.items())==-ymom((Q(0),)*i+(Q(1),),3)/6 for i in range(1,9))
    YW=[[a*t**j for a,t in zip(w,y,strict=True)] for j in range(6)]
    G=[a/6+b for a,b in zip(YW[3],delta,strict=True)]
    XG=[t*g for t,g in zip(x,G,strict=True)]
    LHS=YW[:4]+[delta]
    RHS=[YW[1],[t/2 for t in YW[2]], [t/2+s for t,s in zip(YW[3],delta,strict=True)],
         [(t+3*y0*s)/2 for t,y0,s in zip(YW[4],y,delta,strict=True)],[a*s/4 for a,s in zip(y,delta,strict=True)]]
    P=[[Q(0)]*11 for _ in x]
    for i in range(1,hcount):
        P[i][i]=y[i]/2
        if w[0]:P[i][0]=w[i]*y[i]/(2*w[0])
        elif w[i]*y[i]:return None,'terminal head pole'
        if not paid(P[i][0]):return None,'terminal head pole'
    assert all(allA(P[:hcount],v)==r[:hcount] for v,r in zip(LHS,RHS,strict=True))
    ids={a:i for i,a in enumerate(x)}
    @cache
    def local(i,before):
        ids=(*range(hcount),*before,i)
        M=[[v[j] for j in ids] for v in LHS]; T=[r[i] for r in RHS]
        a,ks=exact(M,T)
        if a is None:return None,ks
        def put(v):
            row=[Q(0)]*11
            for j,w in zip(ids,v,strict=True):row[j]=w
            return row
        p=put(a);U=[put(v) for v in ks]
        return (p,U),None
    idx=ids[f]
    LE,e=local(idx,())
    if LE is None:return None,('first body fails',e)
    return (x,y,B,H,idx,Delta,W,w,delta,YW,G,XG,LHS,RHS,P,ids,local),None

def inputOld(z,u):
    # For u/z=3/5 use immutable compact literal. The optional 3/10
    # subtype needs a separately tested old decoder and is not used yet.
    if 3*z!=5*u:return None
    d=json.loads(Path('compressed9.json').read_text());g=6*z/5
    c=[g*Q(v) for v in d['c']];A=[[g*Q(v) for v in r] for r in d['A']]
    de=[[Q(v)/g**i for v in r] for i,r in enumerate(d['decoder'])]
    assert (c[7],c[8])==(z,u) and all(paid(v) for R in (*A,*de) for v in R)
    return A,c,de

def buildK(BK,pre,z,u):
    x,y,B,H,idx,Delta,W,w,delta,YW,G,XG,LHS,RHS,P,ids,local=BK
    hcount=1+len(H); seq=(*range(hcount),*pre,ids[u],ids[z]); assert len(set(seq))==len(seq)==11
    K=[r[:] for r in P]
    V=[]; prev=[]
    for i in seq[hcount:]:
        a,e=local(i,tuple(sorted(prev)))
        if a is None:return None,('low',len(prev)+1,e)
        K[i],Kern=a
        if x[i] not in (z,u):V.extend((i,r) for r in Kern)
        prev.append(i)
    pp=[tuple(a**j*a*(a-z)*(a-u) for a in x) for j in range(4)]
    top4=[dot(f,[a/5-b for a,b in zip(YW[5],allA(K,YW[4]),strict=True)]) for f in pp]
    top7=[-dot(f,allA(K,XG)) for f in pp]
    cut=[[dot(r,YW[4]),dot(r,XG)] for _,r in V]
    col=[[f[i]*s for (i,_),(s,t) in zip(V,cut,strict=True)] for f in pp]+[[f[i]*t for (i,_),(s,t) in zip(V,cut,strict=True)] for f in pp]
    if not V:return None,('no top variables',)
    # Remove top-inactive kernel columns before synthesis.
    useful=[i for i,a in enumerate(zip(*col,strict=True)) if any(a)]
    if not useful:return None,('no useful top variables',)
    sol,e=exact([[r[i] for i in useful] for r in col],top4+top7,False)
    if sol is None:return None,('top',e)
    for i,a in zip(useful,sol,strict=True):
        j,R=V[i];K[j]=[x+a*y for x,y in zip(K[j],R,strict=True)]
    assert all(allA(K,v)==r for v,r in zip(LHS,RHS,strict=True))
    assert all(dot(f,[a/5-b for a,b in zip(YW[5],allA(K,YW[4]),strict=True)])==0 and dot(f,allA(K,XG))==0 for f in pp)
    Krev=[[K[i][j] for j in seq] for i in seq]; assert all(not a for i,r in enumerate(Krev) for j,a in enumerate(r) if j>i)
    return Krev,None

def merge(K,BK,pre,z,u):
    x,y,B,H,idx,Delta,W,w,delta,YW,G,XG,LHS,RHS,P,ids,local=BK
    order=[*range(1+len(H)),*pre,ids[u],ids[z]]; old,oc,D=inputOld(z,u)
    ff=[x[i] for i in order[::-1]]; n=len(ff)
    A=[[Q(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):A[i][j]=K[n-j-1][n-i-1]
    co=oc+ff; raw=[r+[Q(0)]*n for r in old]; wts=[W[Q(0)]]+[Q(0)]*8+[W[a] for a in ff]
    T=[[a**i for i in range(6)] for a in ff]; J=[[a**(i+1)/(i+1) for i in range(6)] for a in ff]
    for i,t in enumerate(ff):
        vec=[J[i][j]-dot(A[i],[r[j] for r in T]) for j in range(6)]
        raw.append([sum(v*r[j] for v,r in zip(vec,D,strict=True)) for j in range(9)]+A[i])
    for i,j in enumerate((7,8)):
        dr=[Q(0)]*len(raw)
        for k in range(i+1):dr[9+k]+=A[i][k];dr[7+k]-=A[i][k]
        assert raw[9+i]==[a+b for a,b in zip(raw[j],dr,strict=True)],(i,j)
    assert all(sum(r)==c for r,c in zip(raw,co,strict=True))
    for i,j in enumerate((7,8)):
        for row in raw:row[j]+=row[9+i]
        wts[j]+=wts[9+i]
    ids=[i for i in range(len(raw)) if i not in (9,10)]
    A=[[raw[i][j] for j in ids] for i in ids];c=[co[i] for i in ids]; b=[wts[i] for i in ids]
    assert len(A)==18 and all(sum(r)==v for r,v in zip(A,c,strict=True)) and all(not v for i,r in enumerate(A) for j,v in enumerate(r) if j>i)
    D0=lcm(*(a.denominator for r in A for a in r),*(a.denominator for a in b))
    assert paid(Q(1,D0))
    bb=13*dot(b,[x**12 for x in c])-1
    tall=[Q(1)]*18
    for _ in range(12):tall=allA(A,tall)
    t=factorial(13)*dot(b,tall)-1
    mix=130*dot(b,[a*a*v for a,v in zip(c,allA(A,[a**9 for a in c]),strict=True)])-1
    return dict(order=12,stages=18,c=list(map(str,c)),A=[list(map(str,a)) for a in A],b=list(map(str,b)),common_denominator=D0,
                scaled_next_bush=str(bb),scaled_next_tall=str(t),scaled_next_mixed=str(mix),next_num_gcd=gcd(bb.numerator,t.numerator,mix.numerator))

def search(path,nstop):
    D=json.loads(Path(path).read_text()); counts=Counter()
    for order,m in enumerate(D):
        counts['grids tried']+=1
        B,e=rowblock(m)
        if B is None:
            counts[str(e)]+=1
            continue
        x,y,b,h,idx,Del,W,w,d,YW,*_=B
        print('actual paid first body',order,x[idx], 'grid',m,flush=True)
        for Z,U,j in m['copies']:
            z,u=Q(Z),Q(U)
            if inputOld(z,u) is None:continue
            hcount=1+len(h); firsts=(idx, B[15][Q(m['second'],m['m'])]) if 'second' in m else (idx,)
            selfrows=tuple(i for i in range(hcount,len(x)) if x[i] not in (z,u) and i not in firsts)
            for s in permutations(selfrows):
                pre=(*firsts,*s)
                K,e=buildK(B,pre,z,u)
                if K is None:
                    counts[str(e)]+=1
                    continue
                T=merge(K,B,pre,z,u); counts['folddirks']+=1
                suffix=dict(mesh=m,copy=(str(z),str(u)),bodyOrder=[str(x[i]) for i in pre],reverseClocks=list(map(str,([x[i] for i in (*range(hcount),*pre, B[15][u],B[15][z])]))),K=[list(map(str,r)) for r in K]);
                P=('one' if 'second' in m else 'two')+'-head-tableau18-'+str(counts['folddirks'])+'.json'
                Path(P).write_text(json.dumps(T,separators=(',',':'))+'\n')
                Path(P.replace('tableau','data')).write_text(json.dumps(suffix,separators=(',',':'))+'\n')
                print('COMPLETE actual paid fold',P,'D',T['common_denominator'],'defects',T['scaled_next_bush'],T['next_num_gcd'],flush=True)
                if counts['folddirks']>=nstop:print(dict(counts),flush=True);return
    print(dict(counts),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('path',nargs='?',default='ap-candidates-13.json');p.add_argument('--stop',type=int,default=2);ns=p.parse_args();search(ns.path,ns.stop)
