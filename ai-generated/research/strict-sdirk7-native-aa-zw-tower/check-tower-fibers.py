#!/usr/bin/env python3
"""Reconstruct or verify compact local F/H and cubic-unit witnesses."""
import argparse
from importlib.util import spec_from_file_location, module_from_spec
import json
from pathlib import Path
import re
import resource
import sys
from time import monotonic
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_mpoly_ctx, nmod_poly

PRIME=101
EXPECTED=[1,1,2,2,4,4,7,15,17,25,40,44,60,65,175,283,1012]

def load(path):
    spec=spec_from_file_location('strict_sdirk7_tower_geometry',path)
    m=module_from_spec(spec)
    sys.modules[spec.name]=m
    spec.loader.exec_module(m)
    return m

def parse_literal_factors(src):
    rows=re.findall(r'def spectral101Entry(\d+) : Spectral101Entry :=\s+⟨(\d+),\s+(\[[\d, ]+\]),\s+(\[[\d, ]+\]),',src)
    assert [int(i) for i,_,_,_ in rows]==list(range(17))
    return [(int(n),json.loads(a),json.loads(z)) for _,n,a,z in rows]

def run(base, supplied=None):
    g=load(base/'strict-sdirk7-native-aa-cleared-joint-norm'/'check-joint-geometry.py')
    old=g.load(base)
    from geometry import Quadratic, field_coefficients
    q,_,d,f,h=old.projection()
    literal=g.same_native_coefficients(base,q,d,f,h)
    ring=nmod_mpoly_ctx.get(('s','w','z'),PRIME,ordering='lex')
    q,r,d,f,h=[ring.from_dict(t) for t in literal]
    J=f.resultant(h,'z'); assert J.degrees()==(1818,0,0)
    jr=J.to_dict()
    N=lambda a:nmod_poly(a,PRIME)
    S=N([0,1]); G=S**40*(S-1)**6*(S-3)**10*(S-4)**5
    P,R=divmod(N([int(jr.get((i,0,0),0)) for i in range(1819)]),G)
    assert not R and P.degree()==1757
    lc,fs=P.factor()
    fs=sorted(fs,key=lambda a:(a[0].degree(),tuple(int(c) for c in a[0].coeffs())))
    assert all(e==1 for _,e in fs) and [z.degree() for z,_ in fs]==EXPECTED
    oldData=base/'strict-sdirk7-native-aa-mod101-normalization'/'SDIRKSevenAASpectral101Data.lean'
    oldRows=parse_literal_factors(oldData.read_text())
    qtop=[0]*7
    for (i,j,k),c in q.terms():
        if j==3:
            assert i==0
            qtop[k]=int(c)
    if supplied is not None:
        assert len(supplied)==len(fs)
    certs=[]
    for i,((p,_),(n,rr,zr)) in enumerate(zip(fs,oldRows)):
        tic=monotonic()
        assert n==p.degree() and N([-k for k in rr]+[1])==p
        defining=fmpz_mod_poly_ctx(PRIME)([int(c) for c in p.coeffs()])
        assert defining.is_irreducible()
        E=fq_default_ctx(modulus=defining,fq_type='FQ_NMOD',check_modulus=False)
        PZ=fq_default_poly_ctx(E); s=E.gen(); z=E(zr)
        F,H=[field_coefficients(PZ,T,2) for T in (f,h)]
        assert (F.degree(),H.degree())==(30,92)
        assert F(z).is_zero() and H(z).is_zero()
        aspoly=lambda rows:PZ([E(list(bytes.fromhex(a))) for a in rows])
        def enc(v):
            c=[int(a) for a in v.polynomial().coeffs()]
            assert len(c)<=n and all(0<=k<PRIME for k in c)
            return bytes(c+[0]*(n-len(c))).hex()
        def each(T,w):
            return [enc(T[i]) for i in range(w)]
        def read(h):
            c=list(bytes.fromhex(h)); assert len(c)==n and max(c)<PRIME
            return E(c)
        def readPoly(rows,w):
            assert len(rows)==w
            return PZ([read(c) for c in rows])
        Q3=PZ([E(c) for c in qtop])
        if supplied is None:
            iF=F[30].inverse()
            linear,_,B=F.xgcd(H)
            assert linear==PZ([-z,E.one()])
            B=B%F
            gQ,_,iQ=F.xgcd(Q3)
            assert gQ.is_one()
            iQ=iQ%F
        else:
            rec=supplied[i]
            assert rec['factor']==i and rec['width']==n
            iF=read(rec['iF'])
            B=readPoly(rec['hBezout'],30)
            iQ=readPoly(rec['iQ'],30)
        Fmon=F*iF
        assert iF*F[30]==E.one() and Fmon.is_monic() and Fmon.degree()==30
        # Verify quotient identity with no stored high-degree cofactor and
        # no dependence on the xgcd used by generation.
        assert (B*H-PZ([-z,E.one()]))%Fmon==PZ.zero()
        assert (iQ*Q3)%Fmon==PZ.one()
        Q,Bare=[field_coefficients(PZ,T,1,z) for T in (q,r)]
        assert Q.degree()==3 and Q[3]==Q3(z)
        iQ0=iQ(z)
        assert iQ0*Q[3]==E.one()
        Qmon=Q*iQ0
        W=PZ([E.zero(),E.one()]); SP=PZ([s]); ZP=PZ([z])
        Q2=Quadratic(PZ,SP,W)
        rows=g.cleared_rows(Q2,(PZ.zero(),PZ.one()),(SP,-PZ.one()),Q2.lift(ZP))
        a,b=g.det(Q2,*rows[:3])
        K=(Bare+a*a+SP*a*b+W*b*b)%Qmon
        if supplied is None:
            gk,_,inv=Qmon.xgcd(K)
            assert gk.is_one()
            inv=inv%Qmon
        else:
            inv=readPoly(rec['kInv'],3)
        assert (inv*K)%Qmon==PZ.one()
        certs.append({'factor':i,'width':n,'iF':enc(iF),'hBezout':each(B,30),
                      'iQ':each(iQ,30),'kInv':each(inv,3)})
        if supplied is not None:
            assert certs[-1]==rec
        print(f'{i}: width {n}; F30 inverse, H Bezout in monic F, Q leader in whole F, cubic K unit; '
              f'{monotonic()-tic:.2f}s',flush=True)
    assert len(certs)==17
    return certs

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    opt=p.add_mutually_exclusive_group(required=True)
    opt.add_argument('--write',type=Path)
    opt.add_argument('--verify',type=Path)
    p.add_argument('--verify-lean-lead',type=Path)
    a=p.parse_args()
    tic=monotonic()
    data=None if a.verify is None else json.loads(a.verify.read_text())
    rebuilt=run(a.research.resolve(),data)
    if a.verify_lean_lead:
        t=a.verify_lean_lead.read_text().split('def aaFLeadRows : List String :=',1)[1]
        literal=json.loads(t.split('end RKResearch.',1)[0].strip())
        assert literal==[r['iF'] for r in rebuilt]
    if a.write:
        a.write.write_text('[\n'+',\n'.join(json.dumps(q,separators=(',',':')) for q in rebuilt)+'\n]\n')
    print(f'{monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB',flush=True)
