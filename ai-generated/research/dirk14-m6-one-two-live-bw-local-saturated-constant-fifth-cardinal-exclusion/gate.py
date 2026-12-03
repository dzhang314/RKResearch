#!/usr/bin/env python3
"""Exact determinant exclusions for the saturated constant-reduced fifth clean."""
from itertools import combinations
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from sys import argv,path
key="dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion"
here=Path(__file__).resolve().parent
digest=next(k.split("\t")[1] for k in (here/"PINNED.tsv").read_text().splitlines() if k.split("\t")[0]==key)
root=next(Path(p).resolve()/key for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
          if (Path(p)/key/"SHA256SUMS").is_file()
          and sha256((Path(p)/key/"SHA256SUMS").read_bytes()).hexdigest()==digest)
path.insert(0,str(root))
from fixed import Fixed, PRIMES, D
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
from math import comb
if not direct:
    from flint import nmod_mpoly_ctx, nmod_poly

def bound(u,v,maximum=False):
    """Squared determinant valuation/degree bound via all supported permutations."""
    n,m=len(u)-1,len(v)-1
    lines=[[None]*i+u[::-1]+[None]*(m-i-1) for i in range(m)]
    lines += [[None]*i+v[::-1]+[None]*(n-i-1) for i in range(n)]
    state={0:0}
    pick=max if maximum else min
    for row in lines:
        nxt={}
        for used,score in state.items():
            for j,w in enumerate(row):
                if w is None or (used>>j)&1:continue
                key=used|(1<<j)
                nxt[key]=pick(nxt.get(key,score+w),score+w)
        state=nxt
    return state[(1<<(m+n))-1]

def bounds(d):
    pair=lambda a,b,c,m=False: (bound(a,b,m),bound(a,c,m),bound(b,c,m))
    l0=[0,1,2,3,3,3][:d+1]
    v0=pair(l0,l0,[0,0,0,2,2,4,4])
    v1=pair([0,0,0,0,1],[0,1,2,2,2],[0,1,0,1,0,1,2]) if d==4 else (0,0,0)
    M=pair([3,3,3,3,4,5][:d+1],[2*d-1]*(d+1),[4,5,6,5,6,5,6],True)
    assert (v0,v1,M)==((12,12,12),(2,2,4),(44,46,66)) if d==4 else ((v0,v1,M)==((15,12,12),(0,0,0),(70,56,84)))
    return v0,v1,M

def det(C,x,y,d,e):
    p=C.p
    x=(x+[0]*(d+1-len(x)))[::-1]
    y=(y+[0]*(e+1-len(y)))[::-1]
    R=[[0]*i+x+[0]*(e-i-1) for i in range(e)]
    R.extend([0]*i+y+[0]*(d-i-1) for i in range(d))
    prod=1
    for j in range(e+d):
        k=next((k for k in range(j,e+d) if R[k][j]%p),None)
        if k is None:return 0
        if k!=j:R[j],R[k]=R[k],R[j];prod=-prod
        pivot=R[j][j]%p
        prod=prod*pivot%p
        inv=C.inv(pivot)
        for h in range(j+1,e+d):
            x=R[h][j]*inv%p
            if x:
                for i in range(j+1,e+d):
                    R[h][i]=(R[h][i]-x*R[j][i])%p
    return prod

def literal(C,Z,f,M):
    p=C.p; d=len(f)-1
    W=[[0],[0],[0]]
    I=[[1],[1],[1]]
    def pol(u,h):
        return C.norm([sum(int(f[i])*comb(i,j) for i in range(j,d+1))
                        *pow(-Z*u,j,p)*pow(h,d-j,p) for j in range(d+1)])
    F=pol(1,1)
    for k in range(max(M)+1):
        r=(0 if k==0 else k+1) # exclude only the evaluated polynomial division point 1.
        H=(r*r-4*r+1)%p; v=-r*(r+1)%p
        F1,F2=pol(r,1),pol(v,H)
        r3,rm1i=r**3%p,C.inv(r-1)
        P=C.scale(C.sub(C.scale(F,r3*(2-r)),C.scale(F1,2*r-1)),rm1i)
        Q=C.scale(C.sub(C.scale(F,r3*(r-2)*(r+1)**2*(5*r*r-14*r+5)*pow(H,d-4,p)),F2),rm1i)
        J=lambda j:[H*(420//(j+4)),
                    -((1+r)*H+v)*(420//(j+3)),
                    (r*H+(1+r)*v)*(420//(j+2)),
                    -r*v*(420//(j+1))]
        Del=C.sub(C.mul(J(1),J(3)),C.mul(J(2),J(2)))
        assert len(P)<=d+1 and len(Q)<=d+1 and len(Del)<=7
        for i,(a,b,e) in enumerate(((P,Q,d),(P,Del,6),(Q,Del,6))):
            if k>M[i]:continue
            value=det(C,a,b,d,e)
            lead=C.ev(I[i],r)
            assert lead
            x=(value-C.ev(W[i],r))*C.inv(lead)%p
            W[i]=C.add(W[i],C.scale(I[i],x))
            I[i]=C.mul(I[i],[-r,1])
    return W

def fast(C,Z,f,M):
    p=C.p; d=len(f)-1
    c=nmod_mpoly_ctx.get(('A','r'),p)
    A,r=c.gens()
    H=r*r-4*r+1; v=-r*(r+1)
    def comp(y,z):return sum(int(x)*y**i*z**(d-i) for i,x in enumerate(f))
    F=comp(1-Z*A,1)
    P,E=divmod(r**3*(2-r)*F-(2*r-1)*comp(1-Z*A*r,1),r-1)
    Q,F0=divmod(r**3*(r-2)*(r+1)**2*(5*r*r-14*r+5)*H**(d-4)*F-comp(H-Z*A*v,H),r-1)
    assert E.is_zero() and F0.is_zero()
    assert P.degrees()[0]==Q.degrees()[0]==d
    J=lambda i:H*(420//(i+4))-A*((1+r)*H+v)*(420//(i+3))+A**2*(r*H+(1+r)*v)*(420//(i+2))-A**3*r*v*(420//(i+1))
    Del=J(1)*J(3)-J(2)**2
    assert Del.degrees()[0]==6
    out=[]
    for i,(a,b) in enumerate(((P,Q),(P,Del),(Q,Del))):
        x=a.resultant(b,'A')
        assert x.degrees()==(0,M[i])
        z=x.to_dict()
        out.append([int(z.get((0,j),0)) for j in range(M[i]+1)])
    return out

def cof(C,p,n0,n1,M):
    assert len(p)==M+1 and p[-1]%C.p
    assert all(p[j]%C.p==0 for j in range(n0))
    p=p[n0:]
    for _ in range(n1):
        acc=0; q=[]
        for a in reversed(p):
            q.append(acc);acc=(int(a)-acc)%C.p
        assert not acc
        p=list(reversed(q[1:]))
    assert len(p)==M+1-n0-n1 and p[-1]%C.p
    return p

for p in (2591,202751):
    C=Fixed(p,direct)
    for d in (5,4):
        count=0; lead=[1,1,1]; tail=[1,1,1]
        v0,v1,M=bounds(d)
        for t in C.roots:
            for marker in ((None,) if d==5 else tuple(a for a in C.roots if a!=t)):
                f=C.hull(tuple(t0 for t0 in C.roots if t0 not in (t,marker)))
                assert len(f)==d+1 and f[-1]==1
                Z=(1-t)%p
                assert Z
                exact=literal(C,Z,f,M) if direct else fast(C,Z,f,M)
                S=[cof(C,z,a,b,m) for z,a,b,m in zip(exact,v0,v1,M)]
                if direct:
                    assert C.gcd(C.gcd(S[0],S[1]),S[2])==[1]
                else:
                    x,y,z=(nmod_poly(q,p) for q in S)
                    assert x.gcd(y).gcd(z).degree()==0
                for i,s in enumerate(S):
                    lead[i]=lead[i]*s[-1]%p
                    tail[i]=(tail[i]*97+s[0]+s[1])%p
                count+=1
        assert count==(6 if d==5 else 30) and all(lead)
        print(f"{p}: h={7-d} all {count} fixed ordered choices, degrees {tuple(m-a-b for m,a,b in zip(M,v0,v1))}, lead products {tuple(lead)}, low checks {tuple(tail)}; triple gcd 1.")
