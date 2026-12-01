#!/usr/bin/env python3
"""Exact support-minor and outward real audit for two ERK12 tail replacements."""
from argparse import ArgumentParser
import gzip
import json
import sys
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from math import isqrt, prod

GAIN = '69b89f8861c4f57bbd8ebeb6d7d8746247e6d981006801f894a7cb8564759a18'
PFX = '52393576689567345477809458474543221614514244939614654251976445165271358770602000'
p, v = 137, 36

@lru_cache(None)
def size(t):
    return 1 + sum(map(size, t))

def graft(t):
    yield tuple(sorted(t + ((),)))
    for i, e in enumerate(t):
        for x in graft(e):
            yield tuple(sorted(t[:i] + (x,) + t[i+1:]))

def catalog():
    trees = [[()]]
    for _ in range(10):
        trees.append(sorted({t for s in trees[-1] for t in graft(s)}))
    assert list(map(len, trees)) == [1,1,2,4,9,20,48,115,286,719,1842]
    return trees

@lru_cache(None)
def residue(s):
    a = s.split('/')
    return (int(a[0])*pow(int(a[1]),-1,p) if len(a)==2 else int(a[0])) % p

def ev(poly):
    z = 0
    for a in reversed(poly):
        z = (z*v + residue(a)) % p
    return z

@lru_cache(None)
def coeffs(q):
    return tuple(map(ev, q))

def specialize(x, s):
    a, b = coeffs(tuple(map(tuple, x)))
    return (a+s*b) % p

def rooted_profiles(A, trees):
    raw = {}
    for ts in trees:
        for t in ts:
            x = (tuple(prod(w)%p for w in zip(*(raw[ch][1] for ch in t)))
                 if t else (1,)*21)
            raw[t] = x, tuple(sum(a*z for a,z in zip(row,x))%p for row in A)
    return raw

def extend(pivot, vec):
    r = list(vec)
    for j in range(len(r)):
        if r[j]:
            if j not in pivot:
                q = pow(r[j], -1, p)
                pivot[j] = [(a*q)%p for a in r]
                return True
            c = r[j]
            r = [(a-c*b)%p for a,b in zip(r,pivot[j])]
    return False

def detmod(rows):
    M = [r[:] for r in rows]
    d = 1
    for j in range(len(M)):
        i = next((i for i in range(j,len(M)) if M[i][j]),None)
        if i is None:
            return 0
        if i != j:
            M[i],M[j] = M[j],M[i]
            d = -d
        x = M[j][j]
        d = d*x%p
        u = pow(x,-1,p)
        for k in range(j+1,len(M)):
            y = M[k][j]*u % p
            for l in range(j+1,len(M)):
                M[k][l] = (M[k][l]-M[j][l]*y) % p
            M[k][j] = 0
    return d % p

def identity_ranks(D):
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert ev(D['vpoly']) == 0 and ev(D['s2']) == 36
    assert sum(j*residue(q)*pow(v,j-1,p) for j,q in enumerate(D['vpoly']) if j)%p
    trees = catalog()
    out = []
    basis = None
    for s,dets in [(6,(97,42)),(-6,(62,12))]:
        A = [[specialize(x,s) for x in row] for row in D['A']]
        b,c = ([specialize(x,s) for x in D[key]] for key in ('b','c'))
        assert [len(row) for row in A] == list(range(21))
        assert [sum(row)%p for row in A] == c
        assert all(b[-3:]) and len(set(c[-3:]))==3
        R = rooted_profiles(A,trees)
        if basis is None:
            pivot = {}
            basis = [t for ts in trees for t in ts if extend(pivot,R[t][0])]
        assert len(basis) == 21 and size(basis[-2]) == 10 and size(basis[-1]) == 11
        pair = (detmod([list(R[t][0]) for t in basis]),
                detmod([list(R[t][0][1:]) for t in basis[:-1]]))
        assert pair == dets
        out.append(pair)
    print('Both split rank minors:', out, '; last three clocks distinct and all weights nonzero.')
    print('All first-19-preserving two-to-one replacements excluded.')
    return basis

def outward(D,basis):
    from flint import arb, arb_mat, ctx, fmpq, fmpq_poly
    ctx.prec=1200
    q=fmpq
    def horner(c,z):
        out=arb(0)
        for x in reversed(c):
            out=out*z+arb(q(x))
        return out
    v0=q(PFX)/10**len(PFX)
    v1=v0+q(1,10**len(PFX))
    coeff=D['vpoly']
    poly=fmpq_poly(list(map(q,coeff)))
    fac=poly.factor()[1]
    assert poly.degree()==28 and len(fac)==1 and fac[0][1]==1
    assert horner(coeff,arb(v0))*horner(coeff,arb(v1)) < 0
    vbox=arb((v0+v1)/2,(v1-v0)/2)
    assert vbox.contains(v0) and vbox.contains(v1)
    assert not horner([str(i*q(s)) for i,s in enumerate(coeff)][1:],vbox).contains(0)
    rad=horner(D['s2'],vbox)
    assert rad>0
    sbox=rad.sqrt()
    tbox=horner(D['t'],vbox)
    assert 0<sbox<vbox<tbox<1
    def place(x):
        return horner(x[0],vbox)+sbox*horner(x[1],vbox)
    A=[[place(x) for x in row] for row in D['A']]
    c,b=([place(x) for x in D[key]] for key in ('c','b'))
    @lru_cache(None)
    def profile(t):
        return [prod(z) for z in zip(*(advance(ch) for ch in t))] if t else [arb(1)]*21
    @lru_cache(None)
    def advance(t):
        return [sum((a*z for a,z in zip(row,profile(t))),arb(0)) for row in A]
    M=[profile(t) for t in basis[:-1]]
    sol=arb_mat([row[1:] for row in M]).solve(arb_mat([[-row[0]] for row in M]))
    mu=[arb(1)]+[sol[i,0] for i in range(20)]
    assert all(not w.contains(0) for w in b[-3:])
    dz=[m/w for m,w in zip(mu[-3:],b[-3:],strict=True)]
    sol=arb_mat([[arb(1),x,x*x] for x in c[-3:]]).solve(arb_mat([[d] for d in dz]))
    p0,p1,p2=[sol[i,0] for i in range(3)]
    discr=p1*p1-4*p0*p2
    assert not p2.contains(0) and discr>0
    sq=discr.sqrt()
    roots=sorted(((-p1-sq)/(2*p2),(-p1+sq)/(2*p2)),key=lambda x:x.mid())
    for d2,(lo,hi),(glo,ghi) in zip(
        roots,[(499,501),(999,1001)],[(-137,-136),(136,137)],strict=True
    ):
        assert q(lo,1000)<d2<q(hi,1000)
        r19=b[19]*(c[19]-d2)*A[19][18]+b[20]*(c[20]-d2)*A[20][18]
        r20=b[20]*(c[20]-d2)*A[20][19]
        gate=mu[19]*r19-mu[18]*r20
        assert q(glo,1000)<gate<q(ghi,1000)
        print(f'Only candidate terminal clock in ({lo}/1000,{hi}/1000) fails: actual unary minor in ({glo}/1000,{ghi}/1000).')
    print('All first-18-preserving three-to-two replacements excluded.')

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('literal',type=Path)
    ap.add_argument('--rank-only',action='store_true')
    opt=ap.parse_args()
    sys.set_int_max_str_digits(0)
    raw=gzip.decompress(opt.literal.read_bytes())
    assert sha256(raw).hexdigest()==GAIN
    data=json.loads(raw)
    basis=identity_ranks(data)
    if not opt.rank_only:
        outward(data,basis)

if __name__=='__main__':
    main()
