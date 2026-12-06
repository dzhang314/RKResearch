#!/usr/bin/env python3
"""Exact full-tree relative derivative profiles and near-order rate checks."""
from fractions import Fraction as Q
from functools import cache
from collections import defaultdict
from itertools import product
from pathlib import Path
from math import prod
import importlib.util
import sympy as S

@cache
def sz(t):return 1+sum(map(sz,t))
@cache
def fac(t):return sz(t)*prod(map(fac,t))
@cache
def trees(n):
    if n==1:return ((),)
    allsmall=[t for k in range(1,n) for t in trees(k)]
    def go(rem,k):
        if not rem:yield ();return
        for j in range(k,len(allsmall)):
            t=allsmall[j]
            if sz(t)<=rem:
                for u in go(rem-sz(t),j):yield (t,)+u
    return tuple(go(n-1,0))

def data(A,b):
    """Exact occurrence-wise reverse stump derivatives, signed sums before abs."""
    A=[[Q(v) for v in row] for row in A];b=list(map(Q,b));s=len(b)
    @cache
    def ext(t):
        v=phi(t);return tuple(sum(A[i][j]*v[j] for j in range(i)) for i in range(s))
    @cache
    def phi(t):
        children=list(map(ext,t))
        return tuple(prod(v[i] for v in children) for i in range(s))
    @cache
    def response(t):
        d=defaultdict(Q)
        for i,w in enumerate(phi(t)):d['b',i]=b[i]*w
        def reverse(t,ell):
            for c,u in enumerate(t):
                v=phi(u)
                z=[ell[i]*prod(ext(t[k])[i] for k in range(len(t)) if k!=c)
                   for i in range(s)]
                for i in range(s):
                    for j in range(i):d['a',i,j]+=A[i][j]*z[i]*v[j]
                reverse(u,[sum(z[i]*A[i][j] for i in range(j+1,s)) for j in range(s)])
        reverse(t,b)
        w=sum(x*y for x,y in zip(b,phi(t)))
        assert sum(d.values())==sz(t)*w
        return w,dict(d)
    def metric(q):
        delta=Q(0);C=Q(1);count=0
        for n in range(1,q+1):
            for t in trees(n):
                w,d=response(t);delta=max(delta,abs(fac(t)*w-1))
                C=max(C,fac(t)*sum(map(abs,d.values())));count+=1
        return count,delta,C
    def scalar_profile():
        ch=();v=[]
        for l in range(1,s+1):
            w,d=response(ch);v.append((w,sum(map(abs,d.values()))))
            ch=(ch,)
        return v
    return response,metric,scalar_profile,phi

def spine_trees(q):
    def extend(t,k):
        for _ in range(k):t=(t,)
        return t
    def leaves(t,k):return tuple(sorted(t+((),)*k))
    return {t for r in range(q) for j in range(q-r) for k in range(q-r-j)
            for t in (extend(leaves(extend((),k),j),r),
                      leaves(extend(leaves((),j),k),r))}
def spine_metric(response,q):
    return max(Q(1),*(fac(t)*sum(map(abs,response(t)[1].values()))
                       for t in spine_trees(q)))

def clone(A,b,m):
    g=[i for i in range(len(b)) for _ in range(m)]
    return [[A[i][j]/m for j in g] for i in g],[b[i]/m for i in g],g

# Direct polynomial expansion checks the occurrence formula and duplication.
def plus(P,Q0,c=1):
    out=dict(P)
    for k,v in Q0.items():out[k]=out.get(k,Q(0))+c*v
    return {k:v for k,v in out.items() if v}
def times(P,Q0):
    out=defaultdict(Q)
    for a,x in P.items():
        for b,y in Q0.items():out[tuple(sorted(a+b))]+=x*y
    return {k:v for k,v in out.items() if v}
def poly(A,b,t):
    s=len(b)
    @cache
    def phi(t,i):
        r={():Q(1)}
        for u in t:
            z={}
            for j in range(i):
                if A[i][j]:
                    z=plus(z,times(phi(u,j),{():Q(1),(('a',i,j),):Q(1)}),A[i][j])
            r=times(r,z)
        return r
    r={}
    for i in range(s):
        if b[i]:r=plus(r,times(phi(t,i),{():Q(1),(('b',i),):Q(1)}),b[i])
    return r
def profile(P,n):
    return tuple(sum(abs(v) for k,v in P.items() if len(k)==d) for d in range(n+1))
def grouped(P,g):
    R=defaultdict(Q)
    for k,v in P.items():
        m=tuple(sorted((x[0],)+tuple(g[i] for i in x[1:]) for x in k))
        R[m]+=v
    return {k:v for k,v in R.items() if v}

A=[[Q(0),Q(0),Q(0)],[Q(2),Q(0),Q(0)],[Q(-2),Q(1),Q(0)]]
b=[Q(1),Q(-1),Q(1)]
E,c,g=clone(A,b,2)
B,F,R,_=data(A,b);Bt,Ft,Rt,_=data(E,c)
for n in range(1,6):
    for t in trees(n):
        P=poly(A,b,t);Pt=poly(E,c,t)
        w,d=B(t);wt,dt=Bt(t)
        assert P.get((),0)==w==wt==Pt.get((),0)
        assert all(P.get((j,),0)==v for j,v in d.items())
        assert all(Pt.get((j,),0)==v for j,v in dt.items())
        z=profile(P,n);zz=profile(Pt,n)
        assert grouped(Pt,g)==P and all(x<=y for x,y in zip(z,zz))
        assert z[1]==zz[1] and z[-1]==zz[-1]
        Abs=[[abs(v) for v in row] for row in A]
        Wa=data(Abs,list(map(abs,b)))[0](t)[0]
        assert z[-1]==Wa
        for j,v in dt.items():
            k=(j[0],)+tuple(g[i] for i in j[1:])
            assert v==d.get(k,0)/(2 if j[0]=='b' else 4)
t=((),((),))
assert profile(poly(A,b,t),4)==(2,8,16,16,6)
assert profile(poly(E,c,t),4)==(2,8,18,18,6)
print('All trees through5: reverse derivatives, grouping, first/top duplication invariance exact; order4 intermediate counterexample verified.')

# Add five-stage linearly invisible module to classical RK4.
baseA=[[Q(0)]*4 for _ in range(4)]
baseA[1][0]=baseA[2][1]=Q(1,2);baseA[3][2]=Q(1)
baseb=[Q(1,6),Q(1,3),Q(1,3),Q(1,6)]
base=data(baseA,baseb)
x=Q(2);y=Q(3)
def hidden(M):
    A=[row+[Q(0)]*5 for row in baseA]+[[Q(0)]*9 for _ in range(5)]
    u,v,w,r,s=range(4,9)
    A[u][0]=x;A[v][0]=y
    A[w][0]=M*(y-x);A[w][u]=-M*y;A[w][v]=M*x
    A[r][0]=x-1;A[r][w]=1;A[s][0]=y-1;A[s][w]=1
    b=baseb+[Q(-1),Q(1),Q(0),Q(1),Q(-1)]
    return A,b
R0=None
for M in (Q(1),Q(7),Q(100)):
    A,b=hidden(M);res,met,R,phi=data(A,b)
    for n in range(1,6):
        for t in trees(n):assert res(t)[0]==base[0](t)[0]
    t=((),((),))
    assert fac(t)==8 and res(t)[1]['a',6,4]==M*y*(y-x)
    if R0 is None:R0=R()
    assert R()==R0
    # Full reachable algebra separates all stages using trees through 5.
    signatures={tuple(phi(t)[i] for n in range(1,6) for t in trees(n)) for i in range(9)}
    assert len(signatures)==9
    live={i for i,w in enumerate(b) if w}
    for i in reversed(range(9)):
        if any(A[j][i] and j in live for j in range(i+1,9)):live.add(i)
    assert len(live)==9
    Csp=spine_metric(res,4)
    assert 8*abs(M*y*(y-x))<=Csp<=met(4)[2]
    print(f'Hidden M={M}: classical order4 and all grade5 weights preserved; scalar D1 profile fixed; C4={met(4)[2]}, spine={Csp} (minimal 9 stages).')

# Reuse the previously verified lifted constructions; no large tree inventory.
here=Path(__file__).resolve().parent
root=here.parent
BASE=root/'erk-near-order-balanced-hermite-confluent'
spec=importlib.util.spec_from_file_location('balanced_extension',BASE/'extensions'/'verify.py')
ext=importlib.util.module_from_spec(spec);spec.loader.exec_module(ext)
def uniform(p,t):
    r=(p-1)//2 if p%2 else (p-2)//2
    N=p-r-2;s=N+1
    a=S.Rational(r*N*(r+1),r*N*(p+1)-1);d=S.Rational(r+1,p)
    A,b,C,e=ext.tail_one_split(r,s,a,d)
    T=S.eye(p);o=r+1
    for i in range(s):
        for j in range(s):T[o+i,o+j]=0
    T[o,o]=1
    for j in range(s-1):
        if j==0:T[o+j+1,o]=1
        else:T[o+j+1,o+j]=1
        T[o+j+1,o+j+1]=1-d
    A,b=T*A*T.inv(),b*T.inv()
    assert A[r+2,r-1]==0
    return ext.physical(A,b,[[i*t for i in range(r)],[a],[d],[1+i*t for i in range(N)]])
def balanced_odd(p,t):
    r=(p-1)//2
    A,b,A1,b1=ext.odd_lift(p)
    return ext.physical(A+t*A1,b+t*b1,[[i*t*t for i in range(r-1)]+[-t],[S.Rational(1,4)],[1+t]+[1+i*t*t for i in range(r-1)]])
for typ,p,exp in [('uniform',6,1),('uniform',7,2),('uniform',8,3),('balanced',5,2),('balanced',7,6)]:
    for den in (100,1000):
        t=S.Rational(1,den)
        A,b=(uniform if typ=='uniform' else balanced_odd)(p,t)
        A=[[Q(v) for v in row] for row in A.tolist()];b=list(map(Q,list(b)))
        res,met,R,_=data(A,b)
        count,delta,C=met(p);Csp=spine_metric(res,p)
        assert Csp<=C
        print(f'{typ} p={p} t=1/{den}: {count} trees, scaled C_q={float(C*Q(t)**exp):.9g}, spine={float(Csp*Q(t)**exp):.9g}, delta/t^{1 if typ=="uniform" else 2}={float(delta/Q(t)**(1 if typ=="uniform" else 2)):.9g} (exact rational arithmetic).')

# Exact unrestricted-stage conditioning infimum by Euler extrapolation.
def euler_weights(m,p):
    @cache
    def ext(t):
        v=phi(t);s=Q(0);r=[]
        for z in v:r.append(s/m);s+=z
        return tuple(r)
    @cache
    def phi(t):
        cc=list(map(ext,t))
        return tuple(prod(v[i] for v in cc) for i in range(m))
    return {t:sum(phi(t),Q(0))/m for n in range(1,p+1) for t in trees(n)}
for p in (2,3,4,5):
    for m in (20,100,1000):
        ms=list(range(1,p))+[m];xs=[Q(1,n) for n in ms]
        lam=[prod(-y/(x-y) for j,y in enumerate(xs) if i!=j) for i,x in enumerate(xs)]
        W=[euler_weights(n,p) for n in ms]
        C=Q(1)
        for n in range(1,p+1):
            for t in trees(n):
                assert sum(a*w[t] for a,w in zip(lam,W))==Q(1,fac(t))
                C=max(C,n*fac(t)*sum(abs(a)*w[t] for a,w in zip(lam,W)))
        assert C>=p
        # Next chain (order p+1) is not exact, by direct formula.
        from math import comb,factorial
        assert sum(a*Q(comb(n,p+1),n**(p+1)) for a,n in zip(lam,ms))!=Q(1,factorial(p+1))
        print(f'Euler extrapolation p={p}, fine m={m}: exact order, m(C_p-p)={float(m*(C-p)):.9g}.')
