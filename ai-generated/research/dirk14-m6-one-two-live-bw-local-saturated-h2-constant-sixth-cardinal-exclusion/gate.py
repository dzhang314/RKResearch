#!/usr/bin/env python3
"""Exact later clean-cardinal exclusions using nonzero degree-seven/eight errors."""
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

from itertools import product,permutations
rowmin=(0,0,2,2)
rowmax=(2,3,2,3)
groups=[[u for u in product(range(4),repeat=3) if sum(u)==j] for j in range(10)]
wmin=[min(sum(rowmin[i] for i in g) for g in group) for group in groups]
wmax=[max(sum(rowmax[i] for i in g) for g in group) for group in groups]
assert wmin==[0,0,0,0,2,2,4,4,6,6] and wmax==[6,7,8,9,8,9,8,9,8,9]
P0=[0,1,2,3,3,3];Pd=[3,3,3,3,4,5];Qd=[9]*6
v0=(bound(P0,P0),bound(P0,wmin),bound(P0,wmin))
M=(bound(Pd,Qd,True),bound(Pd,wmax,True),bound(Qd,wmax,True))
assert v0==(15,18,18) and M==(70,84,126)
assert max(M)<min(2591,202751)
print("Exact determinant factor bounds and degree maxima:",v0,M)
signedS3=tuple((q,(-1)**sum(q[i]>q[j] for i in range(3) for j in range(i+1,3))) for q in permutations(range(3)))

def delta_coeffs(C,t,new):
    p=C.p
    Z=(1-t)%p
    f=C.hull(tuple(s for s in C.roots if s!=t))
    assert Z and f[-1]==1 and len(f)==6 and C.beta[t]
    slope=C.inv(t*C.ev(f,t))
    Pt=C.scale([0]+f,slope)
    diag=C.ip_at(Pt,t)
    assert diag
    eps7=-15*C.inv(56)*C.inv(154594440)*slope%p
    c7=eps7*C.inv(C.beta[t]*pow(Z,8,p))%p
    c8=(4-28*t*C.inv(27))*C.inv(Z)*c7%p
    assert c7 and c8
    # Independent evaluation of the fixed normalization by Legendre orthogonality.
    L=[-1,56,-756,4200,-11550,16632,-12012,3432]
    assert 2*diag%p==(C.beta[t]*(1-C.ev(L,t)**2))%p
    return f,Z,c7,c8,(diag*C.inv(Z)%p if new else 0)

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
                for i in range(j+1,e+d):R[h][i]=(R[h][i]-x*R[j][i])%p
    return prod

def literal(C,t,new):
    p=C.p
    f,Z,c7,c8,shift=delta_coeffs(C,t,new)
    W=[[0],[0],[0]]
    I=[[1],[1],[1]]
    def pol(u,h):
        return C.norm([sum(int(f[i])*comb(i,j) for i in range(j,6))
                        *pow(-Z*u,j,p)*pow(h,5-j,p) for j in range(6)])
    F=pol(1,1)
    for k in range(max(M)+1):
        r=(0 if k==0 else k+1) # polynomial divisions by r-1 were exact before evaluation.
        H=(r*r-4*r+1)%p; v=-r*(r+1)%p
        F1,F2=pol(r,1),pol(v,H)
        rm1i=C.inv(r-1)
        P=C.scale(C.sub(C.scale(F,r**3*(2-r)),C.scale(F1,2*r-1)),rm1i)
        Q=C.scale(C.sub(C.scale(F,r**3*(r-2)*(r+1)**2*(5*r*r-14*r+5)*H),F2),rm1i)
        sr=((1+r)*H+v)%p
        ss=(r*H+(1+r)*v)%p
        sd=(-r*v)%p
        J=lambda i:C.norm([H*(2520//(i+4))-2520*shift*H,
                   -sr*(2520//(i+3))+2520*shift*sr,
                   ss*(2520//(i+2))-2520*shift*ss,
                   sd*(2520//(i+1))-2520*shift*sd])
        x,y,z,h=J(1),J(2),J(3),C.add(J(4),[2520*H*c7])
        T=C.add(J(5),[2520*H*c8,-2520*sr*c7])
        rows=[[C.scale(y,-1),x,z],[C.scale(z,-1),y,h],[C.scale(h,-1),z,T]]
        # Direct original-row cofactor determinant, independent of FLINT permutation products.
        a,b,c=rows[0];d,e,f0=rows[1];g,y0,k0=rows[2]
        Delta=C.add(C.sub(C.mul(a,C.sub(C.mul(e,k0),C.mul(f0,y0))),
                      C.mul(b,C.sub(C.mul(d,k0),C.mul(f0,g)))),
                    C.mul(c,C.sub(C.mul(d,y0),C.mul(e,g))))
        for i,(a,b,n) in enumerate(((P,Q,5),(P,Delta,9),(Q,Delta,9))):
            if k>M[i]:continue
            value=det(C,a,b,5,n)
            lead=C.ev(I[i],r)
            assert lead
            q=(value-C.ev(W[i],r))*C.inv(lead)%p
            W[i]=C.add(W[i],C.scale(I[i],q))
            I[i]=C.mul(I[i],[-r,1])
    return W

def fast(C,t,new):
    p=C.p
    f,Z,c7,c8,shift=delta_coeffs(C,t,new)
    c=nmod_mpoly_ctx.get(('A','r'),p)
    A,r=c.gens()
    H=r*r-4*r+1; v=-r*(r+1)
    def comp(y,z):return sum(int(x)*y**i*z**(5-i) for i,x in enumerate(f))
    F=comp(1-Z*A,1)
    P,E=divmod(r**3*(2-r)*F-(2*r-1)*comp(1-Z*A*r,1),r-1)
    Q,F0=divmod(r**3*(r-2)*(r+1)**2*(5*r*r-14*r+5)*H*F-comp(H-Z*A*v,H),r-1)
    assert E.is_zero() and F0.is_zero()
    assert P.degrees()[0]==Q.degrees()[0]==5
    sd=2520*shift*(1-A)*(1-r*A)*(H-v*A)
    J=lambda i:H*(2520//(i+4))-A*((1+r)*H+v)*(2520//(i+3))+A**2*(r*H+(1+r)*v)*(2520//(i+2))-A**3*r*v*(2520//(i+1))-sd
    U=2520*H*c7;V=2520*H*c8-2520*A*((1+r)*H+v)*c7
    rows=[[-J(2),J(1),J(3)],[-J(3),J(2),J(4)+U],[-J(4)-U,J(3),J(5)+V]]
    Delta=sum(s*rows[0][i]*rows[1][j]*rows[2][k] for (i,j,k),s in signedS3)
    assert Delta.degrees()==(9,9)
    out=[]
    for i,(a,b) in enumerate(((P,Q),(P,Delta),(Q,Delta))):
        x=a.resultant(b,'A')
        assert x.degrees()==(0,M[i])
        z=x.to_dict()
        out.append([int(z.get((0,j),0)) for j in range(M[i]+1)])
    return out

for p in (2591,202751):
    C=Fixed(p,direct)
    for new in (False,True):
        lead=[1,1,1];dg=sha256()
        for t in C.roots:
            R=literal(C,t,new) if direct else fast(C,t,new)
            S=[]
            for j,(e,v,deg) in enumerate(zip(R,v0,M)):
                assert len(e)==deg+1 and e[-1] and all(not x for x in e[:v])
                g=e[v:];S.append(g)
                lead[j]=lead[j]*g[-1]%p
                for x in g:dg.update(int(x).to_bytes(4,"big"))
            if direct:
                assert C.gcd(C.gcd(S[0],S[1]),S[2])==[1]
            else:
                a,b,c=(nmod_poly(q,p) for q in S)
                assert a.gcd(b).gcd(c).degree()==0
        print(f"{p}: {'new' if new else 'repeat'} all six t, residual degrees {tuple(m-v for m,v in zip(M,v0))}, leads {tuple(lead)}; triple gcd 1; {dg.hexdigest()}.")
