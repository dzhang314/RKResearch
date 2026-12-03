#!/usr/bin/env python3
"""Exact weighted supports and 9-fold contacts, then preserved modular coprimality."""
from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx, nmod_mpoly_ctx
from itertools import combinations
from math import comb

PAID=(2,3,5,7,11,13)
P=103
F=fmpq

def strip(n):
    n=abs(int(n))
    for p in PAID:
        while n and n%p==0:
            n//=p
    return n

def build(pivot,ctx):
    a,r,t=ctx.gens()
    Z=ctx.constant(0)
    inv=lambda n:F(1,n)
    T=[r*inv(5)-3*inv(20),
       r*r*inv(6)+2*r*inv(15)-inv(5),
       r**3*inv(7)+5*r*r*inv(42)+2*r*inv(21)-3*inv(14)]
    H=[[3*inv(10),-6*inv(5),1,0,0],
       [2*inv(5),-6*inv(5),0,1,0],
       [3*inv(7),-8*inv(7),0,0,1]]
    def det(A):
        if len(A)==1:
            return A[0][0]
        return sum(((-1)**j*c*det([R[:j]+R[j+1:] for R in A[1:]])
                    for j,c in enumerate(A[0]) if c),Z)
    K=[j for j in range(3) if j!=pivot]
    v=[Z]*3
    v[K[0]]=T[pivot]
    v[K[1]]=t*T[pivot]
    v[pivot]=-T[K[0]]-t*T[K[1]]
    q=[a**(4-k)*sum((v[j]*H[j][k] for j in range(3)),Z) for k in range(5)]
    b=a*r
    B=lambda k:inv((k+2)*(k+3))
    m=[sum((c*(B(i+k+2)-(a+b)*B(i+k+1)+a*b*B(i+k))
            for k,c in enumerate(q)),Z) for i in range(8)]
    R=[[m[i+j] for j in range(3)] for i in range(6)]
    ms=[det([R[i] for i in rr]) for rr in combinations(range(6),3)]
    Cs=[sum(((j+1)**n*x for j,x in enumerate(ms)),Z) for n in (2,3,5,7)]
    assert all(M.degrees()==(18,12,3) for M in Cs)
    cut=a**9*T[pivot]**9
    G=[Cs[0].resultant(c,'t') for c in Cs[1:]]
    assert all(x%cut==0 for x in G)
    G=[g//cut for g in G]
    assert all(x.degrees()==(90,45,0) for x in G)
    out=[{tuple(map(int,e)):c for e,c in g.to_dict().items()} for g in G]
    assert all(strip(c.denom())==1 for ca in out for c in ca.values())
    return out

def check_edge(M,edge):
    assert all(t==0 for a,k,t in M)
    coeff={(a if edge==0 else 90-a,k):c for (a,k,t),c in M.items()}
    vals=[min(i for i,k in coeff if k==j) for j in range(46)]
    if edge==0:
        assert all(s>=max(0,k-9) for k,s in enumerate(vals))
        assert vals[0]==vals[9]==0 and vals[45]==36
        r0=F(3,4)
        face=fmpq_poly([coeff.get((0,k),0) for k in range(10)])
    else:
        assert all(s>=max(0,36-k) for k,s in enumerate(vals))
        assert vals[0]==36 and vals[36]==vals[45]==0
        r0=F(5,6)
        face=fmpq_poly([coeff.get((0,k),0) for k in range(36,46)])
    r=fmpq_poly([0,1])
    assert face.degree()==9 and face==face[9]*(r-r0)**9
    for i in range(9):
        for k in range(9-i):
            c=sum((coeff.get((i,j),0)*comb(j,k)*r0**(j-k)
                   for j in range(k,46)),F(0))
            assert c==0
    return str(r0)

def mod103(pivot,G,ctx):
    def red(x):
        return int(x.numer()%P)*pow(int(x.denom()%P),-1,P)%P
    forms=[ctx.from_dict({e:red(c) for e,c in g.items()}) for g in G]
    assert all(g.degrees()==(90,45,0) for g in forms)
    rs=[forms[0].resultant(x,'r') for x in forms[1:]]
    a=ctx.gen(0)
    for j,r in enumerate(rs,1):
        D={int(e[0]):int(c) for e,c in r.to_dict().items()}
        assert min(D)==1377 and max(D)==6723
        assert D[1377] and D[6723]
        print('mod103 T'+str(pivot+2),'projection',j,
              'normalized degree',5346,'constant',D[1377],
              'leading',D[6723],flush=True)
    assert rs[0].gcd(rs[1])==a**1377
    print('mod103 T'+str(pivot+2),'normalized gcd 1',flush=True)

if __name__=='__main__':
    Q=fmpq_mpoly_ctx.get(('a','r','t'))
    K=nmod_mpoly_ctx.get(('a','r','t'),P)
    for p in (0,1):
        G=build(p,Q)
        for j,g in enumerate(G):
            roots=[check_edge(g,e) for e in (0,90)]
            print('exact T'+str(p+2),'form',j,'edge contacts',roots,
                  'order >= 9','weighted supports PASS',flush=True)
        mod103(p,G,K)
