#!/usr/bin/env python3
"""Two exact projection axes, projective good-place fibres, and shared outer gate."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, gcd, lcm
import sys
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly, fmpz, fmpz_poly, nmod_poly

sys.set_int_max_str_digits(0)
PAID=(2,3,5,7,11,13)
P=103
DEG=28
BOUND=2*DEG**2
T=[-625,3250,-6300,4840,-160,-1440,432]

def strip(n):
    n=abs(int(n))
    for p in PAID:
        while n and n%p==0:
            n//=p
    return n

def det(A,zero=0):
    if len(A)==1:
        return A[0][0]
    return sum(((-1)**j*a*det([r[:j]+r[j+1:] for r in A[1:]],zero)
                for j,a in enumerate(A[0]) if a),zero)

def outer(u,v,inv,zero):
    rows=[[u**i*inv(i+j+2) for i in range(5)] for j in (0,1)]
    rows += [[sum(((-v)**k*comb(i,k)*inv(k+j+2) for k in range(i+1)),zero)
              for i in range(5)] for j in (0,1)]
    return rows

def cofactor(M,zero):
    return [(-1)**i*det([r[:i]+r[i+1:] for r in M],zero) for i in range(5)]

def beta(j,inv):
    return inv((j+1)*(j+2))

def hankel_moments(q,u,z,inv,zero):
    return [sum((a*(beta(j+i+2,inv)-(u+z)*beta(j+i+1,inv)+u*z*beta(j+i,inv))
                 for i,a in enumerate(q)),zero) for j in range(9)]

sets4=tuple(combinations(range(6),4))
def minors4(m,zero):
    return [det([[m[i+j] for j in range(4)] for i in rows],zero) for rows in sets4]

def integer_filters():
    C=fmpq_mpoly_ctx.get(("u","v"))
    u,v=C.gens()
    z=1-v
    zero=C.constant(0)
    inv=lambda d:fmpq(1,d)
    M=outer(u,v,inv,zero)
    q=cofactor(M,zero)
    assert all(a%(u*v)==0 for a in q)
    q=[a//(u*v) for a in q]
    ms=minors4(hankel_moments(q,u,z,inv,zero),zero)
    assert len(ms)==15
    polynomials=[]
    for j in (2,3,5):
        val=sum(((k+1)**j*a for k,a in enumerate(ms)),zero).to_dict()
        scale=lcm(*(int(c.denom()) for c in val.values()))
        assert strip(scale)==1
        val={power:int(c*scale) for power,c in val.items()}
        content=gcd(*val.values())
        assert strip(content)==1
        val={power:c//content for power,c in val.items()}
        assert tuple(max(power[i] for power in val) for i in range(2))==(DEG,DEG)
        polynomials.append(val)
        print("combination",j,"bidegree",DEG,DEG,"scale",scale,"content",content,flush=True)
    return polynomials

def fixed(a,b):
    m,n=a.degree(),b.degree()
    if m<0 or n<0 or (m<DEG and n<DEG):
        return fmpz(0)
    if m<DEG:
        return b[DEG]**(DEG-m)*a.resultant(b)
    if n<DEG:
        return a[DEG]**(DEG-n)*a.resultant(b)
    return a.resultant(b)

def interpolate(v,X):
    coefficients=[]
    fac=fmpz(1)
    k=0
    while v:
        a,r=divmod(v[0],fac)
        assert r==0
        coefficients.append(a)
        v=[b-a for a,b in zip(v,v[1:])]
        k+=1
        fac*=k
    p=fmpz_poly()
    for k,c in reversed(tuple(enumerate(coefficients))):
        p=p*(X-k)+c
    return p

def projection():
    L=integer_filters()
    X=fmpz_poly([0,1])
    D=(8*X-5)*fmpz_poly(T)
    B=(X-1)**64*D**16
    assert (D.degree(),B.degree())==(7,176)
    for axis in range(2):
        tape=[[fmpz_poly([A.get((k,j) if axis==0 else (j,k),0) for k in range(DEG+1)])
               for j in range(DEG+1)] for A in L]
        def evaluate(a):
            vals=[fmpz_poly([q(a) for q in row]) for row in tape]
            return [fixed(vals[0],p) for p in vals[1:]]
        V=list(zip(*(evaluate(a) for a in range(BOUND+1))))
        extra=[evaluate(-1),evaluate(BOUND+1)]
        residues=[]
        for j,values in enumerate(V):
            A=interpolate(list(values),X)
            assert all(A(a)==extra[i][j] for i,a in enumerate((-1,BOUND+1)))
            Q,R=divmod(A,B)
            assert R==0 and A.degree()==1120 and Q.degree()==944
            assert A[1120]%P!=0 and Q[944]%P!=0
            digest=sha256("|".join(map(str,Q.coeffs())).encode()).hexdigest()
            residues.append(nmod_poly([int(c%P) for c in Q],P))
            print("projection","u" if axis==0 else "v",j+1,
                  "1120/944","lc mod103",int(A[1120]%P),"quotient",digest,flush=True)
        assert residues[0].gcd(residues[1]).is_one()
        print("projection","u" if axis==0 else "v","reduced quotient gcd 1",flush=True)
    return D

def kernel(M,p):
    M=[[int(a)%p for a in r] for r in M]
    d=len(M[0])
    piv=[]
    for j in range(d):
        i=len(piv)
        k=next((k for k in range(i,len(M)) if M[k][j]!=0),None)
        if k is None:
            continue
        M[i],M[k]=M[k],M[i]
        b=pow(M[i][j],-1,p)
        M[i]=[b*a%p for a in M[i]]
        for k in range(len(M)):
            if k!=i:
                b=M[k][j]
                M[k]=[(a-b*c)%p for a,c in zip(M[k],M[i])]
        piv.append(j)
    vectors=[]
    for j in range(d):
        if j not in piv:
            val=[0]*d
            val[j]=1
            for i,k in enumerate(piv):
                val[k]=(-M[i][j])%p
            vectors.append(val)
    return vectors

def split_place(D):
    hull=nmod_poly([int(c%P) for c in D],P)
    roots=sorted(int(a) for a,m in hull.roots() if m==1)
    assert roots==[19,32,36,59,64,65,68]
    inv=lambda d:pow(d,-1,P)
    counts=Counter()
    shared=[]
    for u in roots:
        for v in roots:
            q=kernel(outer(u,v,inv,0),P)
            counts[len(q)]+=1
            z=(1-v)%P
            moments=lambda a:[b%P for b in hankel_moments(a,u,z,inv,0)]
            if len(q)==1:
                ms=[m%P for m in minors4(moments(q[0]),0)]
                assert any(ms)
                if u==z:
                    shared.append((u,v,ms[0]))
            elif len(q)==2:
                a,b=map(moments,q)
                ms=minors4([nmod_poly([x,y],P) for x,y in zip(a,b)],nmod_poly([],P))
                g=nmod_poly([],P)
                for m in ms:
                    g=g.gcd(m)
                assert g.is_one() and any(m%P for m in minors4(b,0))
            else:
                raise AssertionError("unexpected outer kernel")
    assert counts=={1:42,2:7}
    assert shared==[(36,68,54),(68,36,89)]
    print("split place",roots,"kernel dimensions",sorted(counts.items()),
          "collapsed pairs",shared,flush=True)

def actual_shared():
    u=fmpq_poly([0,1])
    inv=lambda d:fmpq(1,d)
    F=fmpq_poly()
    M=outer(u,1-u,inv,F)
    cof=cofactor(M,F)
    assert all(a%(u*(u-1))==0 for a in cof)
    q=[a//(u*(u-1)) for a in cof]
    assert q[4]==fmpq(1,259200)
    m=[sum((a*(beta(i+j+1,inv)-u*beta(i+j,inv)) for i,a in enumerate(q)),F)
       for j in range(10)]
    rows=list(combinations(range(6),5))[:2]
    ms=[det([[m[i+j] for j in range(5)] for i in r],F) for r in rows]
    for a in ms:
        assert all(strip(c.denom())==1 for c in a)
    value=ms[0].resultant(ms[1])
    assert value and strip(value.denom())==1
    residue=int(value.numer()%P)*pow(int(value.denom()%P),-1,P)%P
    assert residue==40
    print("actual shared outer",list(map(lambda a:a.degree(),ms)),
          "resultant numerator",sha256(str(value.numer()).encode()).hexdigest(),
          "residue",residue,flush=True)

if __name__=="__main__":
    split_place(projection())
    actual_shared()
