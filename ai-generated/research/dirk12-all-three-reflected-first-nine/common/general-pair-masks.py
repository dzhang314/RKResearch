#!/usr/bin/env python3
"""Exact CSP tracking the same rational good quotient across all primes."""
from fractions import Fraction as Q
from itertools import combinations,permutations
from pathlib import Path
from runpy import run_path
from functools import lru_cache
import json,sys
PAIRS=tuple(combinations(range(4),2))
EDGES=tuple((q,i,j) for q in range(3) for i,j in PAIRS)
FULL=(1<<len(EDGES))-1
def red(x,p):x=Q(x);return x.numerator*pow(x.denominator,-1,p)%p
def choices13(r,ids,R):
    a=(0,1,red(r,13));lists=[];q=-1;support=[]
    for k,(b,i,j) in enumerate(EDGES):
        w=tuple(rho for rho in R[b] if (ids[i]-a[b]-red(rho,13)*(ids[j]-a[b]))%13==0)
        V=[];M=0
        for v in w:
            q+=1;V.append((v,q));M|=1<<q
        lists.append(V);support.append(M)
    return tuple(lists),tuple(support),(1<<(q+1))-1

def local(r,p,L,Z,scales,forced):
    v=red(r,p);anch=(0,1,v)
    Qids=tuple(tuple((red(x,p),1<<i) for x,i in S) for S in scales)
    Out=set()
    for z in Z:
        u=z*v%p
        nums={x*pow(z,-1,p)%p for x in L if x!=z and (forced or x!=u)}
        assert len(nums)==(4 if forced else 3)
        T=[tuple(nums)] if forced else [(*nums,g) for g in (*nums,*anch)]
        for ts in T:
            for ns in set(permutations(ts)):
                b=0;I=0
                for j,(s,h,k) in enumerate(EDGES):
                    x=(ns[h]-anch[s])%p;y=(ns[k]-anch[s])%p
                    if not x or not y or x==y:b|=1<<j;continue
                    for z0,i in Qids[j]:
                        if (x-z0*y)%p==0:I|=i
                assert b.bit_count()==(0 if forced else 3)
                Out.add((b,I))
    return Out

def survivors(r,rr,ids,F,O):
    R,slot,I=choices13(r,ids,rr)
    init=I
    steps=[(p,local(r,p,L,L,R,True),0) for p,L in F]
    steps += [(p,local(r,p,L,X,R,False),1) for p,L,X in O]
    steps.sort(key=lambda X:len(X[1]))
    All={(0,I)};n=len(O)
    @lru_cache(None)
    def included(B):
        return sum(v for k,v in enumerate(slot) if (B>>k)&1)
    @lru_cache(None)
    def supported(v):
        return sum(1<<j for j,S in enumerate(slot) if v&S)
    for p,C,k in steps:
        n-=k;Next=set()
        for b,I in All:
            for bi,Ii in C:
                Bu=b|bi
                Iv=I&Ii&~included(Bu)
                if ((FULL^Bu)&~supported(Iv)).bit_count()<=3*n:
                    Next.add((Bu,Iv))
        if not Next:return []
        All=Next
    out=[]
    for b,I in sorted(All):
        G=FULL^b
        out.append([dict(edge=EDGES[j],values=[str(x) for x,k in R[j] if (I>>k)&1])
                      for j in range(len(EDGES)) if (G>>j)&1])
    return out

if __name__=='__main__':
    I=run_path(str(Path(__file__).with_name('pair-anchor-batch.py')))['individual']
    C=json.loads(Path('released-u-ratio-primes.json').read_text())
    Y=json.loads(Path('pair-anchor-unhandled.json').read_text())
    N=[]
    for A in Y:
        rec=next(v for v in C if v['r']==A['r'])
        r=Q(A['r']);F=rec['forced'];O=[e for e in rec['optional'] if e[0] in A['primes']]
        V=[]
        assert len(O)<=6
        for z13,ids,Q0 in A['remainders']:
            if Q0[0]=='three individual':
                Q0=[[],[],[]]
            qr=tuple(tuple(map(Q,t)) for t in Q0)
            G=survivors(r,qr,ids,F,O)
            if [] in G:
                ok,S=I(r,F,O,ids)
                print('zero mask individual test',str(r),A['primes'],z13,ids,ok,
                      list(map(str,S)),flush=True)
                if not ok:G=[x for x in G if x]
            if G:V.append(dict(z13=z13,ids=ids,relations=G))
        if V:
            N.append(dict(r=A['r'],primes=A['primes'],conditions=V))
            print('exact CSP remains',A['r'],A['primes'],V,flush=True)
        else:
            print('exact CSP closed',A['r'],A['primes'],flush=True)
    print('mask cases',len(Y),'left',len(N),'U',len({v['r'] for v in N}),flush=True)
    Path('pair-anchor-exact-unhandled.json').write_text(json.dumps(N,separators=(',',':'))+'\n')
