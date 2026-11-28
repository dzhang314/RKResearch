#!/usr/bin/env python3
"""Full finite CSP for exact bad-slot masks at each active collision prime."""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from pathlib import Path
from runpy import run_path
from functools import lru_cache
import json,sys,contextlib,io
PAIRS=tuple(combinations(range(4),2))
EDGES=tuple((q,i,j) for q in range(3) for i,j in PAIRS)
MASK=(1<<len(EDGES))-1
def red(x,p):x=Q(x);return x.numerator*pow(x.denominator,-1,p)%p
def edges13(r,id,rat):
    pp=[];W=0;a=(0,1,red(r,13))
    for k,(q,i,j) in enumerate(EDGES):
        v0,v1=id[i]-a[q],id[j]-a[q]
        R=[c for c in rat[q] if (v0-red(c,13)*v1)%13==0]
        assert len(R)<=1
        pp.append(R[0] if R else None)
        if R:W|=1<<k
    return tuple(pp),W
def local_masks(r,p,L,zroots,scales,was_forced):
    rs=red(r,p);q0=(0,1,rs)
    er=tuple(red(x,p) if x is not None else None for x in scales)
    ans=set()
    for z in zroots:
        inv=pow(z,-1,p)
        W={x*inv%p for x in L if x!=z and (was_forced or x!=z*rs%p)}
        assert len(W)==(4 if was_forced else 3)
        T=[tuple(W)] if was_forced else [tuple(W)+(ghost,) for ghost in (*W,*q0)]
        for proto in T:
            for xs in set(permutations(proto)):
                 Bad=0;P=0
                 for k,(q,i,j) in enumerate(EDGES):
                    x=(xs[i]-q0[q])%p;y=(xs[j]-q0[q])%p
                    e=1<<k
                    if not x or not y or x==y:Bad|=e
                    elif er[k] is not None and (x-er[k]*y)%p==0:P|=e
                 assert Bad.bit_count()==(0 if was_forced else 3)
                 ans.add((Bad,P))
    return ans
def proof_candidates(r,rat,ids,Frc,Opt):
    slopes,H=edges13(r,ids,rat)
    order=[]
    for p,L in Frc:order.append((p,local_masks(r,p,L,L,slopes,True),0))
    for p,L,V in Opt:order.append((p,local_masks(r,p,L,V,slopes,False),1))
    order.sort(key=lambda X:len(X[1]))
    open={(0,H)};K=len(Opt)
    for p,M,pay in order:
        K-=pay
        X=set()
        for B,I in open:
            for Bp,Ip in M:
                G=B|Bp
                U=I&Ip&~G
                if ((MASK^G)&~U).bit_count()<=3*K:
                    X.add((G,U))
        open=X
        if not open:break
    G={MASK^B for B,I in open}
    return slopes,G
if __name__=='__main__':
    I=run_path(str(Path(__file__).with_name('pair-anchor-batch.py')))['individual']
    C=json.loads(Path('released-u-ratio-primes.json').read_text())
    Y=json.loads(Path('pair-anchor-unhandled.json').read_text())
    N=[]
    for A in Y:
        rec=next(q for q in C if q['r']==A['r'])
        r=Q(A['r']);ops=[e for e in rec['optional'] if e[0] in A['primes']]
        V=[]
        for z13,ids,B in A['remainders']:
            no_good_allowed=B[0]=='three individual'
            if no_good_allowed:
                ok,U=I(r,rec['forced'],ops,ids)
                if ok:V.append((z13,ids,'no good pair possible remains',list(map(str,U))))
                else:print('empty good mask individual guard',A['r'],A['primes'],U,flush=True)
                continue
            # Every surviving quotient has one of these two orientations in this batch.
            rs=[tuple(map(Q,x)) for x in B]
            assert all(e in (Q(1,2),Q(2)) for X in rs for e in X)
            S,G=proof_candidates(r,rs,ids,rec['forced'],ops)
            if 0 in G:
                ok,U=I(r,rec['forced'],ops,ids)
                if not ok:
                    print('empty good mask individual guard',A['r'],A['primes'],U,flush=True)
                    G.remove(0)
            if G:
                V.append(dict(z13=z13,ids=ids,
                            eqs=[[(EDGES[i],str(S[i])) for i in range(18) if (g>>i)&1] for g in sorted(G)]))
        if V:
            N.append(dict(r=A['r'],primes=A['primes'],conditions=V))
            print('exact CSP remains',A['r'],A['primes'],V,flush=True)
        else:
            print('exact CSP closed',A['r'],A['primes'],flush=True)
    print('mask cases',len(Y),'left',len(N),'U',len({q['r'] for q in N}),flush=True)
    Path('pair-anchor-exact-unhandled.json').write_text(json.dumps(N,separators=(',',':'))+'\n')
