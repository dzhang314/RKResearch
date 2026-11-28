#!/usr/bin/env python3
"""Full rational local-prime witnesses in the late-zero signed-response family."""
from fractions import Fraction as Q
from itertools import permutations,combinations,product
from math import gcd,lcm
from collections import Counter
from pathlib import Path
from runpy import run_path
import json,argparse
from affine import poly,I,val,dot,rref,pay_affine,paid,unpaid
P=Path(__file__).resolve().parent
Z=run_path(str(P/'construct-late-offset-zero.py'))
E0=run_path(str(P/'rational-nodal-chords.py'))
M=Z['M'];C=Z['C']

def red(a,p):
    a=Q(a);return a.numerator*pow(a.denominator,-1,p)%p
def locally_paid(x,P):return all(x.denominator%p!=0 for p in P)
def local_out(n,P):
    r=1
    for p in P:
        while n%p==0:r*=p;n//=p
    return r
def local_pay(q,B,P):
    env=pay_affine.__globals__
    old=env['unpaid'];env['unpaid']=lambda n:local_out(n,P)
    try:return pay_affine(q,B)
    finally:env['unpaid']=old

def high(E,D,H):
    a,b,c,d=E
    f=poly((0,*C,c,d));T0,T1,T2=[I(f,j) for j in (3,4,5)]
    assert D[a] and D[b]
    Kaa=(1-a)/4;Kbb=(T2/30-(1-a)*T1/24)/(val(f,b)*(b-a)*D[b])
    Kba=((1-b)/4-Kbb)*D[b]/D[a]
    Y=lambda j:val(f,a)*Kaa*H[a][j]+val(f,b)*(Kba*H[a][j]+Kbb*H[b][j])
    u=Y(1)-T0/3;v=Y(0)-I(f,2)/2
    return None if not u else v/u

def local_head_choices(P,T,a,b,h):
    # Three distinct head residues retaining full weight rank in the local solve.
    m0=(Q(1),*C,*T,h)
    L=[]
    for p in P:
        allx={0,*(red(x,p) for x in m0)}
        free={y for y in range(1,p) if (1-y)%p not in allx}
        if any(not locally_paid(x,(p,)) for x in m0):return []
        v=red(a,p);k=red(b,p)
        if v not in free or k not in free or v==k:return []
        so=red(a,p);s1=red(b,p)
        # actual scalar weights are computed after recovering the third Q label
    return []

def mod_options(p,B,R,E,D,h):
    if not locally_paid(R,(p,)) or not all(locally_paid(v,(p,)) for v in D.values()):return []
    free={y for y in range(1,p) if (1-y)%p not in {0,1,*(red(x,p) for x in B)}}
    target=red(R,p)
    U=[]
    for ys in combinations(sorted(free),3):
        if sum(pow(y,-1,p) for y in ys)%p!=target:continue
        Y=tuple((1-y)%p for y in ys)
        X={0,1,*(red(u,p) for u in B),*Y}
        assert len(X)==12
        weights={}
        for x in (1,*Y):
            f=poly(X-{x})
            # Every integral input is an exact field reduction of a paid rational cardinal.
            w0=red(I(f,0),p);v=red(val(f,x),p);assert v
            weights[x]=w0*pow(v,-1,p)%p
        if all(weights.values()):U.append(ys)
    return U
def rep(y,p):
    V=[Q(((y*d+p//2)%p)-p//2,d) for d in (1,2,3,4,5,6,7,8,9,10,11,12)]
    return sorted(set(V),key=lambda x:(x.denominator.bit_length()+abs(x.numerator).bit_length(),abs(x-Q(1,2))))
def cr(a,m,b,n):return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n)
def joined(values,P):
    x,m=0,1
    for a,p in zip(values,P,strict=True):
        x=cr(x,m,a,p);m*=p
    return x if x<=m//2 else x-m
def options(T,E,h,P):
    a,b=E[:2]
    B=(*C,*E);D,H=M['offset'](B);assert D[h]==0 and all(D[t] for t in T)
    rr=high(E,D,H)
    if rr is None or not locally_paid(rr,P):return None
    sl,A,t=M['body_sys'](C,E,rr,D,H)
    V=rref(A,t)
    if V is None:return None
    q,W=local_pay(*V,P)
    if q is None:return None
    R=[mod_options(p,B,rr,E,D,h) for p in P]
    if not all(R):return None
    return B,D,rr,q,sl,R

def actual(B,E,h,D,rho,q,sl,ys,P):
    a,b,c=ys
    if any(not y for y in ys):return None
    X=(1-a,1-b,1-c);V={0,1,*B,*X}
    if len(V)!=12:return None
    W={x:I(f:=poly(V-{x}),0)/val(f,x) for x in V}
    if not (W[1] and all(W[x] for x in X)):return None
    if not all(locally_paid(v,P) for v in W.values()):return None
    t=Z['reverse_full'](E,rho,D,q,sl,ys,W)
    K=t[2];ha=K[t[0].index(h)][t[0].index(E[0])];hb=K[t[0].index(h)][t[0].index(E[1])]
    assert ha and hb
    f=poly((0,*C,*[x for x in E if x not in (E[0],h)]))
    assert hb==val(f,E[0])*(1-E[0])**2*D[E[0]]/(20*val(f,h)*(E[1]-E[0])*D[E[1]])
    meta=dict(canonical_six_body=list(map(str,sorted(set(B)-{h}))),late_zero_clock=str(h),
             late_to_first=str(ha),late_to_second=str(hb),rho=str(rho),heads=list(map(str,ys)),local_primes=list(P))
    F,R=Z['fold'](*t,W[0],json.loads((Z['ROOT']/'boole-target-old.json').read_text()),h,meta)
    if any(F['common_denominator']%p==0 for p in P):return None
    e=[Q(F['scaled_next_'+k]) for k in ('bush','tall','mixed')]
    if not all(any(red(v,p) for v in e) for p in P):return None
    F['unit_defects_by_prime']={str(p):[red(v,p) for v in e] for p in P}
    return F,R

def try_single(P,L):
    count=Counter()
    p=P[0]
    for T in L:
        F={0,1,*(red(x,p) for x in (*C,*T))}
        for a,b,c in permutations(T):
            for h0 in sorted(set(range(p))-F):
                for sh in rep(h0,p)[:3]:
                    for E in ((a,b,sh,c),(a,b,c,sh)):
                        o=options(T,E,sh,P)
                        count['causal scalar body checked']+=1
                        if not o:continue
                        B,D,rho,q,sl,S=o
                        count['local body and head residues']+=1
                        for s in S[0]:
                            for f,g,k in permutations(s):
                                for yy,zz in product(rep(f,p)[:3],rep(g,p)[:3]):
                                    w=rho-1/yy-1/zz
                                    if not w or red(1/w,p)!=k:continue
                                    t=actual(B,E,sh,D,rho,q,sl,(yy,zz,1/w),P)
                                    if t:return t,count
    return None,count

def try_combined(P,L):
    count=Counter()
    for T in L:
        F={p:{0,1,*(red(x,p) for x in (*C,*T))} for p in P}
        hh=tuple(sorted(set(range(p))-F[p]) for p in P)
        for a,b,c in permutations(T):
            for hp in product(*hh):
                sh=Q(joined(hp,P))
                if sh in {0,1,*C,*T}:continue
                for E in ((a,b,sh,c),(a,b,c,sh)):
                    o=options(T,E,sh,P);count['causal scalar body checked']+=1
                    if not o:continue
                    B,D,rho,q,sl,S=o
                    count['local body and head residues']+=1
                    for h in product(*(tuple(y for x in p for y in permutations(x)) for p in S)):
                        y1=Q(joined(tuple(t[0] for t in h),P));y2=Q(joined(tuple(t[1] for t in h),P))
                        yf=rho-1/y1-1/y2
                        if not yf:continue
                        y3=1/yf
                        assert all(red(y3,p)==v[2] for p,v in zip(P,h,strict=True))
                        t=actual(B,E,sh,D,rho,q,sl,(y1,y2,y3),P)
                        if t:return t,count
    return None,count

def main():
    pa=argparse.ArgumentParser();pa.add_argument('path',type=Path);pa.add_argument('--prime',type=int,nargs='+',required=True);pa.add_argument('--rounds',type=int,default=3);pa.add_argument('--maxbits',type=int,default=144)
    x=pa.parse_args();P=tuple(x.prime)
    L=[]
    for a in E0['points'](x.rounds,x.maxbits):
        S=E0['split'](*a)
        if S in L or len({0,1,*C,*S})!=8:continue
        if not all(locally_paid(t,P) for t in S):continue
        if any(len({red(t,p) for t in (0,1,*C,*S)})!=8 for p in P):continue
        L.append(S)
    L.sort(key=lambda q:sum(abs(x.numerator).bit_length()+x.denominator.bit_length() for x in q))
    print('clean body splits before head release:',P,len(L),flush=True)
    sys=(try_single if len(P)==1 else try_combined)(P,L)
    z,t=sys;print('local exact tap outcomes',P,dict(t),flush=True)
    if not z:return
    F,R=z;x.path.write_text(json.dumps(F,separators=(',',':'))+'\n');x.path.with_name(x.path.stem+'-reverse.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
    print('PAID local scope',P,'the actual literal:',{n:F[n] for n in ('canonical_six_body','late_zero_clock','heads','unit_defects_by_prime','common_denominator')},flush=True)
if __name__=='__main__':main()
