#!/usr/bin/env python3
"""Exact prime and prime-power specializations of one non-origin literal."""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import hashlib,argparse,json,sys,sympy as S

@lru_cache(maxsize=50000)
def red(a,M):return F(a).numerator*pow(F(a).denominator,-1,M)%M
def ev(poly,x,M):
    n=0
    for a in reversed(poly):n=(a+x*n)%M
    return n
def nest(poly,args,M):
    if not args:return red(poly,M)
    return ev([nest(q,args[:-1],M)for q in poly],args[-1],M)
def der(poly,x,M):
    return ev([i*a for i,a in enumerate(poly)if i],x,M)
def content(L):
    if isinstance(L,str):yield L
    elif isinstance(L,list):
        for i in L:yield from content(i)
    else:
        for v in L.values():yield from content(v)
def quad(P,M):
    c,b,a=P
    assert a==1
    d=(b*b-4*c)%M
    if not d:return []
    s=S.sqrt_mod(d,M)
    if s is None:return []
    return [(-b+sgn*int(s))*pow(2,-1,M)%M for sgn in (1,-1)]

def pick(J,p,dens):
    if any(q%p==0 for q in dens):return None
    U=[red(z,p)for z in J["relations"]["R"]]
    for t in range(p):
        if ev(U,t,p) or not der(U,t,p):continue
        D=[nest(z,[t],p)for z in J["relations"]["g"]]
        for d in quad(D,p):
            A=[nest(z,[t,d],p)for z in J["relations"]["a"]]
            for a in quad(A,p):
                E=nest(J["normalized_order11_bush_defect"],[t,d,a],p)
                if E:return (t,d,a,E)
    return None

def lift(J,p,k,seed):
    M=p;t,d,a,E=seed
    for _ in range(1,k):
        N=M*p
        def lift_scalar(roots,x):
            u=ev(roots,x,N)
            assert u%M==0 and der(roots,x,p)
            v=(-u//M)*pow(der(roots,x,p),-1,p)%p
            x+=M*v
            assert not ev(roots,x,N)
            return x
        t=lift_scalar([red(z,N)for z in J["relations"]["R"]],t)
        d=lift_scalar([nest(z,[t],N)for z in J["relations"]["g"]],d)
        a=lift_scalar([nest(z,[t,d],N)for z in J["relations"]["a"]],a)
        M=N
    u=nest(J["normalized_order11_bush_defect"],[t,d,a],M)
    assert u%p==E
    return (t,d,a,u)

def trees():
    N=[1];density=[1];children=[()]
    def root(rem,start,n):
        if not rem:yield ()
        else:
            for i in range(start,n):
                if N[i]>rem:break
                for t in root(rem-N[i],i,n):yield (i,)+t
    for p in range(2,11):
        n=len(N)
        for t in root(p-1,0,n):
            g=p
            for i in t:g*=density[i]
            N.append(p);children.append(t);density.append(g)
    assert len(N)==1205 and N[485]==9 and N[486]==10
    return density,children
gamma,shape=trees()
def verify(J,M,roots):
    t,d,a,e=roots
    use=lambda x:nest(x,[t,d,a],M)
    A=[list(map(use,row))for row in J["A"]]
    assert all(not x for i,row in enumerate(A)for x in row[i:])
    b=list(map(use,J["b"]))
    c=list(map(use,J["clocks"]))
    assert c==[sum(row)%M for row in A]
    assert e==(11*sum(x*pow(z,10,M)for x,z in zip(b,c))-1)%M
    W=[(1,)*15]
    Z={}
    for j,T in enumerate(shape):
        if T:
            phi=[1]*15
            for u in T:
                if u not in Z:
                    z=W[u]
                    Z[u]=[sum(v*w for v,w in zip(row,z))%M for row in A]
                phi=[(a*b)%M for a,b in zip(phi,Z[u])]
            if j<486:W.append(phi)
        else:phi=W[0]
        assert (gamma[j]*sum(x*y for x,y in zip(b,phi))-1)%M==0,(j,M)
    return True
def main():
    p=argparse.ArgumentParser()
    p.add_argument("literal",type=Path);p.add_argument("prior",type=Path)
    p.add_argument("--limit",type=int,default=6000);p.add_argument("--check",action="store_true")
    p.add_argument("--emit",type=Path)
    P=p.parse_args()
    J=json.loads(P.literal.read_text())
    dens={F(q).denominator for q in content([J[k]for k in ("relations","A","b","clocks","normalized_order11_bush_defect")])}
    x=[z[0]for z in json.loads((P.prior/"erk10-stepanov-all-primes/seeds.json").read_text())["seeds"]]
    y=[q["p"]for q in json.loads((P.prior/"erk10-fifteen-signed-pair-primes/prime-literals.json").read_text())]
    known=set(x+y+[17,29])
    data=[]
    for p in S.primerange(11,P.limit+1):
        p=int(p)
        if p in known:continue
        seed=pick(J,p,dens)
        if seed is None:continue
        l2=lift(J,p,2,seed)
        l3=lift(J,p,3,seed)
        if P.check:
            assert verify(J,p,seed) and verify(J,p*p,l2) and verify(J,p**3,l3)
        data.append([p,list(seed),list(l2),list(l3)])
    public=[a[0]for a in data]
    print("literal SHA256",hashlib.sha256(P.literal.read_bytes()).hexdigest(),flush=True)
    print("new relative to cited explicit lists through",P.limit,":",len(data),
          "of which ≤3000",sum(p<=3000 for p in public),flush=True)
    print("primes",public,flush=True)
    print("simple three-polynomial root chain and unit bush through p³",len(data),"cases",flush=True)
    if P.check:print("all 1205 literal conditions independently checked modulo p, p², p³",flush=True)
    if P.emit: P.emit.write_text(json.dumps(data,separators=(",",":"))+"\n")
if __name__=="__main__":main()
