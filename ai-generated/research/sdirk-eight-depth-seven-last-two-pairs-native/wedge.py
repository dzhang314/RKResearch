"""Original-field division-free 9x10 signed minor cross product; normalize only common rational integer contents."""
from pathlib import Path
import sys,itertools,math,json,time
sys.set_int_max_str_digits(0)
import quintic_bank as tb
from quintic_bank import Q,Z,f,D,sp,degbits
from flint import nmod_poly as NP
def primitives(ps):
    d=math.lcm(*(int(v.denom()) for v in ps));ts=[v.numer()*(d//int(v.denom())) for v in ps]
    c=math.gcd(*(int(v.content()) for v in ts));assert c
    return [Q(v//c) for v in ts]
def certificate(F):
    Z0=Q([])
    M=[[F[i//5][j-i%5] if 0<=j-i%5<=5 else Z0 for i in range(10)] for j in range(10)]
    print('physical (5,5) power columns',flush=True)
    dp={():Q([1])}
    for j in range(1,10):
        keys=list(itertools.combinations(range(10),j));vals=[]
        for tup in keys:
            v=sum((dp[tup[:k]+tup[k+1:]]*(M[j][n] if (j-1-k)%2==0 else -M[j][n]) for k,n in enumerate(tup) if M[j][n] and dp[tup[:k]+tup[k+1:]]),Z0);vals.append(f(v))
        dp=dict(zip(keys,primitives(vals)))
        print('exterior row',j,'states',len(dp),'max coefficient bits',max(degbits(v)[1] for v in dp.values()),flush=True)
    z=[v*(-1)**i for i,v in enumerate(dp[tup]for tup in (tuple(k for k in range(10)if k!=i) for i in range(10)))]
    out=[tb.dot(v,z) for v in M];assert out[0] and not any(out[1:])
    w=out[0];W=w.numer();d=int(w.denom());c=int(W.content());W=W//c
    assert W.gcd(D)==1
    print('actual Bezout 2 x 5 numerators',max(degbits(t) for t in z),'; nonzero target',degbits(w),'primitive',W.degree(),int(W.height_bits()) if hasattr(W,'height_bits') else max(abs(int(v)).bit_length()for v in W),flush=True)
    for p in (97,101,103,107,109,113,127,257,1009,65537):
        R=NP(list(map(int,D)),p);T=NP(list(map(int,W)),p);h,a,b=R.xgcd(T)
        if h==1 and R.degree()==42 and T.degree()==W.degree():break
    else:raise ValueError('no full place')
    print('entire univariate integer D/W coprimality place',p,'(all residues) degrees',R.degree(),T.degree(),'; certificates',a.degree(),b.degree(),flush=True)
    return z,w,(W,c,d),(p,a,b)
