#!/usr/bin/env python3
"""One integer outer integrality tape, two modular inner cuts, and geometric fibres."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, gcd, lcm
import sys
from flint import (fmpq, fmpq_mpoly_ctx, fmpz, fmpz_poly,
                   nmod_mpoly_ctx, nmod_poly)

sys.set_int_max_str_digits(0)
PAID=(2,3,5,7,11,13)
P=103
D=28
BOUND=2*D**2
T=[-625,3250,-6300,4840,-160,-1440,432]

def strip(n):
    n=abs(int(n))
    for p in PAID:
        while n and n%p==0:
            n//=p
    return n

def det(A,zero):
    if len(A)==1:
        return A[0][0]
    return sum(((-1)**j*a*det([r[:j]+r[j+1:] for r in A[1:]],zero)
                for j,a in enumerate(A[0]) if a),zero)

def outer(u,v,inv,zero):
    rows=[[u**i*inv(i+j+2) for i in range(5)] for j in (0,1)]
    rows += [[sum(((-v)**k*comb(i,k)*inv(k+j+2) for k in range(i+1)),zero)
              for i in range(5)] for j in (0,1)]
    return rows

def cof(M,zero):
    return [(-1)**i*det([r[:i]+r[i+1:] for r in M],zero)
            for i in range(len(M[0]))]

def moments(q,u,z,inv,zero):
    beta=lambda j:inv((j+2)*(j+3))
    return [sum((a*(beta(j+i+2)-(u+z)*beta(j+i+1)+u*z*beta(j+i))
                 for i,a in enumerate(q)),zero) for j in range(8)]

def hankel(m):
    return [[m[i+j] for j in range(4)] for i in range(5)]

def minors(M,zero):
    return [det([M[i] for i in rows],zero) for rows in combinations(range(5),4)]

def tape(ctx,inv,exps):
    u,v,*_=ctx.gens()
    zero=ctx.constant(0)
    q=cof(outer(u,v,inv,zero),zero)
    assert all(a%(u*v)==0 for a in q)
    q=[a//(u*v) for a in q]
    H=hankel(moments(q,u,1-v,inv,zero))
    ms=minors(H,zero)
    return q,H,[sum(((k+1)**j*a for k,a in enumerate(ms)),zero) for j in exps]

def fixed(a,b):
    m,n=a.degree(),b.degree()
    if m<0 or n<0 or (m<D and n<D):
        return fmpz(0)
    if m<D:
        return b[D]**(D-m)*a.resultant(b)
    if n<D:
        return a[D]**(D-n)*a.resultant(b)
    return a.resultant(b)

def interpolate(v,X):
    coefficients=[]
    fact=fmpz(1)
    k=0
    while v:
        n,r=divmod(v[0],fact)
        assert r==0
        coefficients.append(n)
        v=[b-a for a,b in zip(v,v[1:])]
        k+=1
        fact*=k
    p=fmpz_poly()
    for k,c in reversed(tuple(enumerate(coefficients))):
        p=p*(X-k)+c
    return p

def integral_parameter():
    ctx=fmpq_mpoly_ctx.get(('u','v'))
    _,_,forms=tape(ctx,lambda n:fmpq(1,n),(2,3))
    coeffs=[]
    for j,f in enumerate(forms,2):
        vals=f.to_dict()
        den=lcm(*(int(a.denom()) for a in vals.values()))
        vals={e:int(a*den) for e,a in vals.items()}
        content=gcd(*vals.values())
        assert strip(den)==strip(content)==1 and f.degrees()==(D,D)
        coeffs.append([fmpz_poly([vals.get((k,i),0)//content for k in range(D+1)])
                       for i in range(D+1)])
        print('exact outer form',j,'bidegree',D,D,'scale',den,'content',content,flush=True)
    def at(a):
        G=[fmpz_poly([c(a) for c in row]) for row in coeffs]
        return fixed(*G)
    X=fmpz_poly([0,1])
    R=interpolate([at(a) for a in range(BOUND+1)],X)
    assert R(-1)==at(-1) and R(BOUND+1)==at(BOUND+1)
    A,r=divmod(R,(X-1)**64)
    assert r==0 and (R.degree(),A.degree())==(1120,1056)
    record=(int(A[1056]%P),int(A(0)%P),int(A(1)%P))
    assert record==(39,44,29)
    print('outer exact degree 1120/1056','lc,0,1 mod103',record,'quotient',
          sha256('|'.join(map(str,A.coeffs())).encode()).hexdigest(),flush=True)

def modular_projection():
    ctx=nmod_mpoly_ctx.get(('u','v','x'),P)
    u,v,x=ctx.gens()
    Z=ctx.constant(0)
    inv=lambda a:pow(a,-1,P)
    q,H,L=tape(ctx,inv,(2,3,5,7))
    raw=sum((a*(x**(i+3)*inv(i+3)-u*x**(i+2)*inv(i+2))
             for i,a in enumerate(q)),Z)
    cut=x**2*(x-u)**2
    assert raw%cut==0
    I=raw//cut
    V=sum((a*x**i for i,a in enumerate(cof(H[:3],Z))),Z)
    assert I.degrees()[2]==V.degrees()[2]==3
    inner=I.resultant(V,'x')
    assert inner.degrees()==(78,81,0)
    for var,node in (('v',u),('u',v)):
        gcdp=ctx.constant(0)
        for source in L[1:]:
            r=L[0].resultant(source,var)
            gcdp=gcdp.gcd(r)
        assert max(gcdp.degrees())==766
        gcdp=gcdp.gcd(L[0].resultant(inner,var))
        hull=(8*node-5)*sum((c*node**j for j,c in enumerate(T)),Z)
        B=(node-1)**64*hull**16
        assert max(gcdp.degrees())==176 and gcdp%B==0
        print('mod103 axis',var,'outer/inner degrees',766,176,flush=True)

def kernel(M):
    M=[[a%P for a in r] for r in M]
    piv=[]
    for j in range(5):
        i=len(piv)
        k=next((k for k in range(i,len(M)) if M[k][j]),None)
        if k is None:
            continue
        M[i],M[k]=M[k],M[i]
        c=pow(M[i][j],-1,P)
        M[i]=[a*c%P for a in M[i]]
        for k in range(len(M)):
            if k!=i:
                c=M[k][j]
                M[k]=[(a-c*b)%P for a,b in zip(M[k],M[i])]
        piv.append(j)
    out=[]
    for j in range(5):
        if j not in piv:
            q=[0]*5
            q[j]=1
            for i,k in enumerate(piv):
                q[k]=-M[i][j]%P
            out.append(q)
    return out

def projective_fibres():
    x=nmod_poly([0,1],P)
    hull=(8*x-5)*nmod_poly(T,P)
    roots=sorted(int(a) for a,m in hull.roots() if m==1)
    assert roots==[19,32,36,59,64,65,68]
    counts=Counter()
    collapsed=[]
    inv=lambda a:pow(a,-1,P)
    for u in roots:
        for v in roots:
            z=(1-v)%P
            Q=kernel(outer(u,v,inv,0))
            counts[len(Q)]+=1
            def h(q):
                return [a%P for a in moments(q,u,z,inv,0)]
            if len(Q)==1:
                ms=[a%P for a in minors(hankel(h(Q[0])),0)]
                assert any(ms)
                if u==z:
                    collapsed.append((u,v,ms[0]))
            elif len(Q)==2:
                a,b=map(h,Q)
                Z=nmod_poly([],P)
                H=hankel([nmod_poly([c,d],P) for c,d in zip(a,b)])
                g=Z
                for m in minors(H,Z):
                    g=g.gcd(m)
                assert g.is_one() and any(m%P for m in minors(hankel(b),0))
            else:
                raise AssertionError('unexpected q kernel')
    assert counts=={1:42,2:7}
    assert [x[:2] for x in collapsed]==[(36,68),(68,36)]
    print('original projective fibres',sorted(counts.items()),
          'collapsed',collapsed,flush=True)

if __name__=='__main__':
    integral_parameter()
    modular_projection()
    projective_fibres()
