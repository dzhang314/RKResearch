#!/usr/bin/env python3
"""Independent exact arithmetic for the arbitrary debit-clock read invariance."""
from fractions import Fraction as F
from itertools import permutations
from math import prod
from os import environ,pathsep
from pathlib import Path
from hashlib import sha256
from runpy import run_path

def trim(a):
    a=list(map(F,a))
    while a and a[-1]==0:a.pop()
    return a
def add(a,b):
    return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def sc(a,c):
    return trim(t*c for t in a)
def mul(a,b):
    if not a or not b:return []
    out=[F(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):out[i+j]+=u*v
    return trim(out)
def ev(a,z):
    q=F(0)
    for k in reversed(a):q=q*z+k
    return q
def jp(a,x):return sum(c*x**(i+1)/(i+1) for i,c in enumerate(a))
def interp(xs,ys):
    p=[]
    for i,x in enumerate(xs):
        q=[F(1)]
        for j,y in enumerate(xs):
            if i!=j:q=mul(q,[-y,F(1)])
        p=add(p,sc(q,ys[i]/ev(q,x)))
    assert [ev(p,x) for x in xs]==list(ys)
    return p
def dd(xs,ys):
    return sum(v/prod(x-z for z in xs if z!=x) for x,v in zip(xs,ys))
def newton(xs):
    # P[0] is y, P[j] is the anchored hull of the first j nonzero clocks.
    P=[[F(0),F(1)]]
    for y in xs:P.append(mul(P[-1],[-y,F(1)]))
    return P
def profile(xs,theta,sigma,eta):
    P=newton(xs);a,b,*_=xs
    Delta=[-(sigma*a+eta*a*a),sigma,eta]
    B=[F(1)]
    B.append((jp(P[2],a)+ev(P[2],theta)*ev(Delta,b))/jp(P[2],b))
    for i in (3,4,5):
        w=dd(xs[:i], [q*jp(P[i],x) for q,x in zip(B, xs[:i-1])]+[F(0)])
        goal=eta*ev(P[3],theta) if i==3 else F(0)
        final=xs[i-1]
        B.append((goal-w)*prod(final-z for z in xs[:i-1])/jp(P[i],final))
    # Make the exact scalar residual linear functional as a polynomial in its output.
    Q=[sc(Delta,-theta)]
    for j in (1,2):
        Q.append(add([-jp(P[j],a)],sc(Delta,-ev(P[j],theta))))
    for j,m in ((3,2),(4,2),(5,3)):
        z=interp(xs[:j],[-B[i]*jp(P[j],xs[i]) for i in range(j)])
        assert len(z)<=m+1
        Q.append(z)
    assert ev(Q[0],a)==0
    for j in range(1,6):
        assert all(ev(Q[j],xs[i])==-B[i]*jp(P[j],xs[i]) for i in range(j))
    def res(p):
        r=[]
        for u,v in reversed(list(zip(P,Q))):
            if len(p)<len(u):continue
            assert len(p)==len(u)
            t=p[-1];p=add(p,sc(u,-t));r=add(r,sc(v,t))
        assert not p
        return r
    return P,B,Delta,res

n=0;badB=0;skips=0
nodes=[F(1,17),F(3,13),F(4,11),F(7,13),F(8,9)]
for xs in permutations(nodes):
    a,b,c,_,_=xs
    P=newton(xs)
    if any(not jp(P[i],xs[i-1]) for i in (2,3,4,5)):
        skips+=1;continue
    for theta in (F(-2),a/2,F(13,12)):
        assert theta not in [0,*xs,1]
        for sig,eta in ((F(2,3),F(-1,5)),(F(-3,7),F(11,12))):
            P,B,Delta,R=profile(xs,theta,sig,eta)
            if any(x==0 for x in B):badB+=1;continue
            eta1=dd(xs[:3],[B[i]*jp(P[3],x) for i,x in enumerate(xs[:3])])/ev(P[3],1)
            sig1=(B[1]*jp(P[2],b)-jp(P[2],a))/((b-a)*ev(P[2],1))-eta1*(a+b)
            P1,BB,Delta1,R1=profile(xs,F(1),sig1,eta1)
            assert P==P1 and B==BB
            assert R(P[4])==R1(P[4]) and R([0]+P[4])==R1([0]+P[4])
            for g in ([F(1)],[F(0),F(1)],[F(-11,8),F(1)],[F(0),F(0),F(1)]):
                p=[interp((F(0),*xs[:i]),[F(0)]+[ev(g,x)/B[j] for j,x in enumerate(xs[:i])])
                   for i in range(1,6)]
                output=[B[i]*jp(z,x)+ev(R(z),x) for i,(z,x) in enumerate(zip(p,xs))]
                output1=[B[i]*jp(z,x)+ev(R1(z),x) for i,(z,x) in enumerate(zip(p,xs))]
                common=add(sc(Delta,-ev(p[2],theta)),sc(Delta1,ev(p[2],F(1))))
                assert [u-v for u,v in zip(output,output1)]==[ev(common,x) for x in xs]
                assert all(dd(tuple(xs[j] for j in I),[output[j] for j in I])
                           ==dd(tuple(xs[j] for j in I),[output1[j] for j in I])
                           for I in [(0,1,2,3),(0,1,2,4),(0,1,2,3,4)])
                n+=1
assert n==2880 and badB==0 and skips==0,(n,badB,skips)
print(f"{n} exact rational read comparisons at two different debit clocks, including half-clock.")
if environ.get("RK_M5_REPLAY_FIXED")=="1":
    here=Path(__file__).resolve().parent
    name="dirk14-m5-nonzero-pool-gamma-zero-canonical-fixed-debit"
    pins=dict(s.split("\t") for s in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=[Path(x) for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    base=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
              and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
    run_path(str(base/"replay.py"),run_name="__main__")
