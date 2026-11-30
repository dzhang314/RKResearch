#!/usr/bin/env python3
"""Deterministic exact lower certificate. No stored large polynomial or CRT table."""
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from math import comb
from pathlib import Path
import resource
import sys
import time

from flint import fmpq, fmpq_poly, fmpz_poly, fmpz_mpoly_ctx, nmod_mpoly_ctx, nmod_poly
from geometry import geometric_audit

prior=Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-fourth-seam'/'check-fourth-seam.py'
sp=spec_from_file_location('strict_sdirk7_prior_seam',prior)
pre=module_from_spec(sp); sys.modules[sp.name]=pre; sp.loader.exec_module(pre)
from strict_sdirk7_prior_seam import causal_core, U, V, Z, divides

SYM=fmpz_mpoly_ctx.get(('s','w','z'),ordering='lex')
S,W,Zs=SYM.gens()
POINTS=((0,40,4,False),(1,6,2,False),(3,10,1,True),(4,5,2,True))


def primitive(A):
    return A/A.content()


def arithmetic(t,x):
    return 2*t*t*(t-1)-2*t*(t-2)*(2*t-1)*x+(t-2)*(t-1)**2*x**2


def leg3(x):
    return 20*x**3-30*Z*x**2+12*Z**2*x-Z**3


def leg4(x):
    return 70*x**4-140*Z*x**3+90*Z**2*x**2-20*Z**3*x+Z**4


def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])


def front(f,g,L):
    rows=[]
    for x in (1,1+f,1+2*f):
        a,b=arithmetic(f,x),arithmetic(g,Z-x)
        rows.append((a*a,a*b,L(x)))
    return det3(*rows)


def legendre_projection():
    a,b=front(U,V,leg3),front(U,V,leg4)
    c,d=front(V,U,leg3),front(V,U,leg4)
    K=primitive(a*d+b*c); assert K.degrees()==(19,19,11)
    guards=U**3*V**3
    for t in (U,V):guards*=(1+2*t-t*t)*(-2+t+4*t*t-t**3)
    D=divides(K,guards)
    assert D.degrees()==(11,11,11) and len(D.to_dict())==1669
    return D


def symmetric(A):
    n=max(A.degrees()[0],A.degrees()[1]); powers=[SYM.constant(2),S]
    for i in range(2,n+1):powers.append(S*powers[-1]-W*powers[-2])
    src=A.to_dict(); G=SYM.constant(0)
    for (i,j,k),a in src.items():
        assert a==src.get((j,i,k),0)
        if i<j:continue
        term=a*W**j*Zs**k
        G+=term if i==j else term*powers[i-j]
    return G


@cache
def projection():
    Q,R,_=causal_core(); D=legendre_projection()
    Q,R,D=tuple(map(symmetric,(Q,R,D)))
    assert Q.degrees()==(3,3,6) and R.degrees()==(3,3,14) and D.degrees()==(11,11,11)
    F=primitive(divides(Q.resultant(R,'w'),Zs**16))
    H=primitive(Q.resultant(D,'w'))
    assert F.degrees()==(9,0,30) and H.degrees()==(33,0,92)
    assert (len(F.to_dict()),len(H.to_dict()))==(300,3101)
    return Q,R,D,F,H


def specialize(A,s0):
    coeff=[0]*(A.degrees()[2]+1)
    for (i,j,k),c in A.terms():
        assert j==0
        coeff[k]+=int(c)*s0**i
    return fmpz_poly(coeff)


def read(P,j):
    return P[j] if j<=P.degree() else fmpq(0)


def truncated_inverse(P,e):
    c=read(P,0); assert c
    r=[1/c]
    for i in range(1,e):r.append(-sum(read(P,j)*r[i-j] for j in range(1,i+1))/c)
    R=fmpq_poly(r)
    assert (R*P).truncate(e)==fmpq_poly([1])
    return R


def shift_outer(A,s0,e,reciprocal):
    k=A.degrees()[2]; pol=[[0]*e for _ in range(k+1)]
    for (i,j,q),a in A.terms():
        assert j==0
        if reciprocal:q=k-q
        for h in range(min(i+1,e)):pol[q][h]+=int(a)*comb(i,h)*s0**(i-h)
    return [fmpq_poly(p) for p in pol]


def norm_jet(F,H,s0,e,r,reciprocal):
    """Prove the full resultant vanishes modulo (s-s0)^e by exact local norm."""
    ft=shift_outer(F,s0,e,reciprocal); ht=shift_outer(H,s0,e,reciprocal)
    n=len(ft)-1; w=truncated_inverse(ft[-1],e); ft=[(c*w).truncate(e) for c in ft]
    f=[fmpq_poly([read(c,i) for c in ft]) for i in range(e)]
    assert r==next(i for i,c in enumerate(f[0].coeffs()) if c)
    assert f[0].degree()==n and 1<=r<n
    A=[fmpq_poly([0]*r+[1])]; B=[f[0].right_shift(r)]
    b0=truncated_inverse(B[0],r)
    zero=fmpq_poly([]); one=fmpq_poly([1])
    for i in range(1,e):
        D=f[i]-sum((A[j]*B[i-j] for j in range(1,i)),zero)
        ai=(D*b0).truncate(r); diff=D-ai*B[0]; assert not diff.truncate(r)
        bi=diff.right_shift(r); assert ai.degree()<r and bi.degree()<n-r
        A.append(ai); B.append(bi)
    assert all(sum((A[j]*B[i-j] for j in range(i+1)),zero)==f[i] for i in range(e))
    c=[fmpq_poly([read(a,i) for a in A]) for i in range(r)]
    # Reduce H by the degree-r monic factor in (Q[t]/t^e)[Z].
    for i in range(len(ht)-1,r-1,-1):
        for j in range(r):ht[i-r+j]-=(ht[i]*c[j]).truncate(e)
    # Columns of multiplication by H in the free basis 1,Z,...,Z^(r-1).
    cols=[ht[:r]]
    for i in range(1,r):
        last=cols[-1]; lead=last[-1]
        cols.append([(last[j-1] if j else zero)-(lead*c[j]).truncate(e) for j in range(r)])
    @cache
    def det(mask):
        if not mask:return one
        row=r-mask.bit_count(); acc=fmpq_poly([]); sign=1
        for col in range(r):
            if mask>>col&1:
                acc+=(sign*cols[col][row]*det(mask^(1<<col))).truncate(e); sign=-sign
        return acc
    assert not det((1<<r)-1)


def exact_small(F,H):
    for (s0,e,r,rev),m,deg in zip(POINTS,(4,2,0,0),((30,92),(30,92),(29,87),(28,87))):
        f,h=[specialize(J,s0) for J in (F,H)]
        assert (f.degree(),h.degree())==deg
        g=f.gcd(h); assert g//g.content()==fmpz_poly([0]*m+[1])
        norm_jet(F,H,s0,e,r,rev)
        print(f'exact s={s0}: direct z-gcd z^{m}, local rank {r}, norm zero mod t^{e}',flush=True)


def modular(Q,R,D,F,H,prime=101):
    C=nmod_mpoly_ctx.get(('s','w','z'),prime,ordering='lex')
    q,r,d,f,h=[C.from_dict(P.to_dict()) for P in (Q,R,D,F,H)]
    assert (f.degrees(),h.degrees())==((9,0,30),(33,0,92))
    J=f.resultant(h,'z'); bound=F.degrees()[0]*H.degrees()[2]+F.degrees()[2]*H.degrees()[0]
    assert J.degrees()==(bound,0,0) and bound==1818
    js=J.to_dict(); pl=nmod_poly([int(js.get((i,0,0),0)) for i in range(bound+1)],prime)
    X=nmod_poly([0,1],prime); G=nmod_poly([1],prime)
    for top,e,*_ in POINTS:G*=(X-top)**e
    fl,rem=divmod(pl,G); assert not rem and fl.degree()==1757
    assert all(fl(top)!=0 for top,*_ in POINTS)
    def leadingW(A):
        coeff=[0]*(A.degrees()[2]+1)
        for (i,j,k),a in A.terms():
            if j==3:
                assert i==0
                coeff[k]=int(a)
        return nmod_poly(coeff,prime)
    q3,r3=[leadingW(A) for A in (q,r)]
    assert q3.degree()==6 and r3.degree()==14
    assert q3.gcd(r3)==nmod_poly([1],prime)
    geometric_audit(prime,fl,q,r,d,f,h)


if __name__=='__main__':
    tic=time.monotonic()
    Q,R,D,F,H=projection()
    exact_small(F,H)
    modular(Q,R,D,F,H)
    print(f'COMPLETE: {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB max RSS')
