#!/usr/bin/env python3
"""Exact independent stdlib replay of all proper-pole and infinity options.

Slope norms: sampled literal 5x5 multiplication determinants/interpolation.
Finite algebras: squarefree radicals and Euclidean dynamic idempotent splits,
not a finite field factorization library. Third norm: integer reconstruction.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial
import argparse
import json
import struct
from pathlib import Path

import fixed_data  # noqa: F401, byte-pinned fixed Lobatto data
from replay import (
    setup, tables, moment_polys, ratios as scalar_ratios, gates as scalar_gates, ROOTS, D
)
from universal import build

TERMS = build()
assert TERMS == json.loads(Path(__file__).with_name("norm.json").read_text())
JSETS = tuple(range(2,7))


def deriv(B,f):
    return B.trim(i*a for i,a in enumerate(f) if i)


def gcd(B,f,g):
    while g:
        f,g=g,B.rem(f,g)
    return B.sc(f,B.inv(f[-1])) if f else []


def rad(B,f):
    if len(f)<=1:
        return [1]
    q=B.exact(f,gcd(B,f,deriv(B,f)))
    return B.sc(q,B.inv(q[-1]))


class Split(Exception):
    def __init__(self, polys):
        self.polys=polys


class E:
    """Monic squarefree finite product algebra; split only for a used nonunit."""
    def __init__(self,B,mod):
        assert len(mod)>=2 and mod[-1]==1
        self.B=B
        self.mod=mod
        self.d=len(mod)-1
        self.high=[B.rem([0]*i+[1],mod) for i in range(self.d,2*self.d-1)]
        assert self.d*(B.p-1)**2<2**64
    def c(self,a):
        return self.B.c(a)
    def rem(self,f):
        return self.B.rem(f,self.mod) if len(f)>self.d else f
    def gen(self):
        return self.rem([0,1])
    def add(self,a,b):
        return self.B.add(a,b)
    def sub(self,a,b):
        return self.B.add(a,self.B.sc(b,-1))
    def sc(self,a,s):
        return self.B.sc(a,s)
    def mul(self,a,b):
        if not a or not b:return []
        if len(a)==1:return self.sc(b,a[0])
        if len(b)==1:return self.sc(a,b[0])
        n=len(a)+len(b)-1
        if min(len(a),len(b))>=4:
            v=sum(x<<(64*i) for i,x in enumerate(a))
            w=sum(x<<(64*i) for i,x in enumerate(b))
            c=struct.unpack("<"+"Q"*n,(v*w).to_bytes(8*n,"little"))
        else:
            c=[0]*n
            for i,x in enumerate(a):
                for j,y in enumerate(b):c[i+j]+=x*y
        out=list(c[:self.d])
        for i,x in enumerate(c[self.d:]):
            if x:
                for j,h in enumerate(self.high[i]):out[j]+=x*h
        return self.B.trim(out)
    def sum(self,ts):
        return self.B.sum(ts)
    def prod(self,ts):
        ans=[1]
        for v in ts:ans=self.mul(ans,v)
        return ans
    def powers(self,a,n):
        out=[[1]]
        for _ in range(n):out.append(self.mul(out[-1],a))
        return out
    def val(self,f,a):
        out=[]
        for v in reversed(f):
            out=self.add(self.mul(out,a),self.c(v))
        return out
    def inv(self,x):
        assert x
        return list(self._inv(tuple(x)))

    @lru_cache(maxsize=2048)
    def _inv(self,x):
        B=self.B
        if len(x)==1:return (B.inv(x[0]),)
        a,b=self.mod,list(x)
        v,w=[],[1]
        while b:
            q,r=B.div(a,b)
            a,b=b,r
            v,w=w,B.add(v,B.sc(B.mul(q,w),-1))
        assert a
        if len(a)>1:
            g=B.sc(a,B.inv(a[-1]))
            other=B.exact(self.mod,g)
            assert len(other)>1
            raise Split((g,other))
        z=tuple(self.rem(self.sc(v,B.inv(a[0]))))
        assert self.mul(list(x),list(z))==[1]
        return z


class P:
    """Polynomials over E, ordinary monic Euclidean operations."""
    def __init__(self,E):
        self.E=E
    def co(self,a,i):
        return a[i] if i<len(a) else []
    def trim(self,a):
        a=list(a)
        while a and not a[-1]:a.pop()
        return a
    def add(self,a,b):
        return self.trim(self.E.add(self.co(a,i),self.co(b,i)) for i in range(max(len(a),len(b))))
    def sc(self,a,b):
        return self.trim(self.E.sc(x,b) for x in a)
    def scale(self,a,b):
        return self.trim(self.E.mul(x,b) for x in a)
    def sub(self,a,b):
        return self.add(a,self.sc(b,-1))
    def sum(self,L):
        a=[]
        for b in L:a=self.add(a,b)
        return a
    def mul(self,a,b):
        if not a or not b:return []
        if len(a)==1:return self.scale(b,a[0])
        if len(b)==1:return self.scale(a,b[0])
        E=self.E
        out=[[] for _ in range(len(a)+len(b)-1)]
        for i,x in enumerate(a):
            if not x:continue
            for j,y in enumerate(b):
                if y:out[i+j]=E.add(out[i+j],E.mul(x,y))
        return self.trim(out)
    def product(self,L):
        out=[[1]]
        for a in L:out=self.mul(out,a)
        return out
    def rem(self,f,g):
        if len(f)<len(g):return f
        f=list(f)
        E=self.E
        d=len(g)-1
        inv=E.inv(g[-1])
        for n in range(len(f)-1,d-1,-1):
            if f[n]:
                a=E.mul(f[n],inv)
                j=n-d
                for i in range(d):
                    if g[i]:f[j+i]=E.sub(f[j+i],E.mul(a,g[i]))
            f.pop()
        return self.trim(f)
    def gcd(self,a,b):
        while b:a,b=b,self.rem(a,b)
        return self.scale(a,self.E.inv(a[-1])) if a else []
    def ev(self,f,a):
        E=self.E
        out=[]
        for x in reversed(f):out=E.add(E.mul(out,a),x)
        return out


def generic_residues(B,X,V,p5,w,four,clean,a,b,e):
    m,f=moment_polys(B,p5)
    ht=[];tt=[]
    for s in range(56):
        rho=scalar_ratios(B,w,[[0]*i+[B.at(m[i],s)] for i in range(5)])
        T,H,_=scalar_gates(B,X,V,four,clean,rho,a,b,[s*e%B.p,1])
        F=[B.at(v,s) for v in f]
        ht.append(B.norm(F,H))
        tt.append(B.norm(F,T))
    H=B.interp(ht[:55])
    T=B.interp(tt[:54])
    assert B.at(H,55)==ht[55] and all(B.at(T,k)==tt[k] for k in (54,55))
    r=B.product([(-B.inv(j))%B.p,1] for j in range(2,6) for _ in range(3*(j-1)))
    H,T=B.exact(H,r),B.exact(T,r)
    assert len(H)==25 and len(T)==24
    g=gcd(B,H,T)
    assert len(g)==20
    return rad(B,g)


def args_tables(B,R,beta,z,e,a=None,b=None):
    X,V,p5,w,four,clean=tables(B,R,beta,z,e)
    # Independent sixth-ratio and x-coefficient cards.
    I={r:B.J(p5,r) for r in R}
    A6=B.cards(R); a0=B.inv(I[z]*A6[z][5])
    coeffz={r:-a0*I[r]*A6[r][5]%B.p for r in X}
    dG=[(j+1)*v for j,v in enumerate(D)]
    inverse_g={r:B.inv(beta[r]*B.at(dG,1-r)) for r in R}
    inv_card={}
    for r in R:
        inv_card[r]=[
            sum((-1)**i*comb(j,i)*A6[r][j]*inverse_g[r] for j in range(i,6))%B.p
            for i in range(6)
        ]
    al=1-z
    basis=[]
    for k in range(2,5):
        d=B.inv((k+2)*(k+3))
        f=[6*(k-1)*pow(al,k,B.p)*d%B.p,-12*k*pow(al,k-1,B.p)*d%B.p,0,0,0]
        f[k]=1
        assert B.J([0]+f,al)==B.J([0,0]+f,al)==0
        basis.append(f)
    Jq=[B.inv(i+1)*pow(al,i+1,B.p)%B.p for i in range(6)]
    R4card=B.cards(X)
    R4coef={r:[I[r]*sum((-1)**i*comb(j,i)*R4card[r][j] for j in range(i,5))%B.p
               for i in range(5)] for r in X}
    return X,V,p5,w,four,clean,coeffz,inv_card,basis,Jq,R4coef


def h_t(P,D5,a,b,e,rho,A,S):
    X,V,p5,w,four,clean,*_=D5
    E=P.E
    ca,cb=a**3*(a-2*b),b**3*(2*a-b)
    def amt(U,t):
        tail=P.product(rho[r] for r in U if r not in (a,b,t))
        if t==a:return P.sc(tail,ca*(b-a))
        if t==b:return P.sc(tail,cb*(a-b))
        return P.mul(tail,P.add(P.sc(rho[a],ca*(b-t)),P.sc(rho[b],cb*(a-t))))
    T=P.sum(P.mul(amt(V,v), P.sum(P.sc(rho[r],four[v][r]) for r in V)) for v in V)
    H=P.mul(P.add(A,P.scale([[1]],E.sc(S,e))),P.sum(P.sc(amt(X,r),clean[r]) for r in X))
    return H,T


def eig_rows(P,D5,A,S):
    B=P.E.B;p5=D5[2];w=D5[3];E=P.E
    m,f=moment_polys(B,p5)
    FW=[E.val(v,S) for v in f]
    AP=[[[1]]]
    for j in range(4):AP.append(P.mul(AP[-1],A))
    moments=[P.scale(v,E.val(s,S)) for v,s in zip(AP,m)]
    rw={r:P.sum(P.sc(m,row[i+1]) for i,m in enumerate(moments)) for r,row in w.items()}
    return FW,rw,moments


def actual_row(P,D5,A,S):
    f,rw,ms=eig_rows(P,D5,[A] if A else [],S)
    E=P.E;B=E.B
    p5=D5[2];w=D5[3]
    if not any(ms):
        # A normalized nonzero limit at a collapsed resonance never disappears.
        assert not A and E.d==1
        jj=[j for j in JSETS if S==[B.inv(j)]]
        assert len(jj)==1
        j=jj[0];v=[0]*6;v[0]=p5[j];v[j-1]=-p5[1]
        return {r:P.trim([E.c(sum(row[i+1]*v[i] for i in range(5)))]) for r,row in w.items()}
    for v in ms:
        if v:
            assert len(v)==1
            E.inv(v[0])  # Dynamic split if that leading moment is zero on a component.
            break
    return rw


def make_plan():
    """Choose a sparse multivariate Horner plan for the fixed integer norm."""
    base=[((15-sum(ex),*ex),k) for ex,k in TERMS]
    def descend(ts,order):
        if not order:
            assert len(ts)==1
            return 0,ts[0][1]
        i=order[0]
        groups={}
        for ex,k in ts:groups.setdefault(ex[i],[]).append((ex,k))
        prev=0; cost=0; kids=[]
        # Evaluate upward and reverse: top child starts unchanged, then apply
        # one multiply for each jump to a lower exponent.
        keys=sorted(groups,reverse=True)
        for m,q in enumerate(keys):
            n,x=descend(groups[q],order[1:])
            cost+=n
            j=keys[m+1] if m+1<len(keys) else 0
            if q-j:cost+=1
            kids.append((q-j,x))
        if len(kids)==1 and kids[0][0]==0:return cost,kids[0][1]
        return cost,(i,kids)
    return min((descend(base,ord0) for ord0 in permutations(range(5))),key=lambda e:e[0])[1]


PLAN=make_plan()


def testing_norm(P,ws,Q):
    # Have leading W^15 times the exact monic norm, not an inflated resultant.
    factors=[ws[4],P.sc(ws[3],-1),ws[2],P.sc(ws[1],-1),ws[0]]
    caches=[{0:[[1]],1:P.rem(v,Q)} for v in factors]
    def power(i,n):
        z=caches[i]
        if n not in z:
            h=power(i,n//2)
            a=P.rem(P.mul(h,h),Q)
            z[n]=P.rem(P.mul(a,z[1]),Q) if n%2 else a
        return z[n]
    def evaluate(x):
        if isinstance(x,int):
            d=P.E.c(x)
            return [d] if d else []
        i,q=x
        v=[]
        for j,y in q:
            a=evaluate(y)
            v=P.add(v,a)
            if j and v:v=P.rem(P.mul(v,power(i,j)),Q)
        return v
    return P.rem(evaluate(PLAN),Q)


def pole_check(E,D5,z,rr):
    X,V,p5,w,four,clean,coeffz,card,basis,Jq,R4coef=D5
    P0=P(E)
    rv={r:P0.co(u,0) for r,u in rr.items()}
    rv[z]=E.sum(E.sc(rv[r],coeffz[r]) for r in X)
    q=[E.sum(E.sc(rw,card[r][i]) for r,rw in rv.items()) for i in range(6)]
    R4=[E.sum(E.sc(rv[r],R4coef[r][i]) for r in X) for i in range(5)]
    Q=P0.trim(q)
    assert Q
    E.inv(Q[-1])  # Ensure the current polynomial degree on each component.
    # Independent exit if a complementary class was seen: tau is a
    # common root of the actual reflected quartic and of Q.
    assert P0.gcd(Q,P0.trim(R4))==[[1]]
    jq=E.sum(E.sc(y,k) for y,k in zip(q,Jq))
    al=1-z; B=E.B
    L=[E.sub(E.sc(q[0],B.J(b,al)),E.sc(jq,b[0])) for b in basis]
    Vt=[P0.trim(E.c(y) for y in f) for f in basis]
    cr=[P0.sub(P0.scale(Vt[(j+2)%3],L[(j+1)%3]),P0.scale(Vt[(j+1)%3],L[(j+2)%3]))
        for j in range(3)]
    ws=[P0.sum(P0.sc(v,h[i]) for v,h in zip(cr,basis)) for i in range(5)]
    # GCD for all affine choices without factoring or inverting a moving root.
    g=P0.gcd(Q,testing_norm(P0,ws,Q))
    assert g==[[1]],("finite residual pole",E.B.p,z,E.mod,g)
    if len(Q)<6:
        assert R4[4]
        E.inv(R4[4])  # Separate infinity guard for a Q/R common root.
        # Projective pole [1:0], basis evaluation is (0,0,1).
        inf=[P0.trim([E.sub(E.sc(L[1],basis[0][i]),E.sc(L[0],basis[1][i]))])
             for i in range(5)]
        h=testing_norm(P0,inf,[[],[1]])
        assert len(h)==1
        E.inv(h[0])  # If not a unit, split; this condition would detect infinity.
        return Counter(poleRows=E.d,poleDegree=(len(Q)-1)*E.d,infinity=E.d)
    return Counter(poleRows=E.d,poleDegree=(len(Q)-1)*E.d,quintic=E.d)


def check_residue(E,D5,z,e,a,b,A,S):
    P0=P(E)
    rho=actual_row(P0,D5,A,S)
    H,T=h_t(P0,D5,a,b,e,rho,[A] if A else [],S)
    for v in (H,T):
        if v:
            assert len(v)==1
            E.inv(v[0])  # Split when rejection is not uniform.
            return Counter(rejected=E.d)
    return pole_check(E,D5,z,rho)


def do_fixed(B,mod,D5,z,e,a,b,S):
    cnt=Counter()
    if len(mod)<=1:return cnt
    try:
        E0=E(B,mod)
        cnt.update(check_residue(E0,D5,z,e,a,b,E0.gen(),E0.c(S)))
    except Split as t:
        for u in t.polys:cnt.update(do_fixed(B,u,D5,z,e,a,b,S))
    return cnt


def do_generic(B,mod,D5,z,e,a,b):
    cnt=Counter()
    if len(mod)<=1:return cnt
    try:
        e0=E(B,mod); P0=P(e0); S=e0.gen()
        f,rho,_=eig_rows(P0,D5,[[],[1]],S)
        H,T=h_t(P0,D5,a,b,e,rho,[[],[1]],S)
        phi=P0.gcd(P0.gcd(f,H),T)
        if len(phi)==1:return cnt
        if len(phi)==2:
            return check_residue(e0,D5,z,e,a,b,e0.sc(phi[0],-1),S)
        assert e0.d==1,("unhandled nonlinear A fiber",B.p,z,e,a,b,mod,phi)
        assert all(len(c)<=1 for c in phi)
        a_mod=rad(B,[c[0] if c else 0 for c in phi])
        return do_fixed(B,a_mod,D5,z,e,a,b,S[0] if S else 0)
    except Split as s:
        for u in s.polys:
            cnt.update(do_generic(B,u,D5,z,e,a,b))
    return cnt


def run(p,limit=None):
    B,R,beta=setup(p)
    count=0;generic=Counter();fixed=Counter()
    for z in R:
        for e in (r for r in R if r!=z):
            D5=args_tables(B,R,beta,z,e)
            X,V,p5,w,four,clean,*_=D5
            _,f=moment_polys(B,p5)
            for a,b in combinations(V,2):
                g=generic_residues(B,X,V,p5,w,four,clean,a,b,e)
                for j in JSETS:
                    s=B.inv(j)
                    l=[-s%B.p,1]
                    q,r=B.div(g,l)
                    if not r:
                        generic.update(do_generic(B,l,D5,z,e,a,b))
                        g=q
                    fixed.update(do_fixed(B,[0,1],D5,z,e,a,b,s))
                    if j<=5:
                        F=[B.at(v,s) for v in f]
                        A=B.exact(F,[0]*(j-1)+[1])
                        assert len(A)==7-j and A[0] and A[-1]==1
                        fixed.update(do_fixed(B,rad(B,A),D5,z,e,a,b,s))
                generic.update(do_generic(B,g,D5,z,e,a,b))
                count+=1
                if limit and count==limit:
                    print(p, count, "generic", dict(generic), "fixed slopes", dict(fixed), flush=True)
                    return
        print(p, "through", z, count, "generic", dict(generic), "fixed", dict(fixed), flush=True)
    assert count==180
    print(p, "verified final census plus Q/R gcd and third norm", flush=True)
    assert generic==Counter(rejected=180,poleRows=2880,poleDegree=14400,quintic=2880)
    assert fixed==Counter(rejected=2160,poleRows=540,poleDegree=2700,quintic=540)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--prime",type=int)
    ap.add_argument("--limit",type=int)
    ns=ap.parse_args()
    for p in ([ns.prime] if ns.prime else ROOTS):
        run(p,ns.limit)
