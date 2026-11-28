"""Exact leading invariance and complete field fibres of the large HH factor."""
from pathlib import Path
import sys, argparse, json
from flint import fmpz_poly,nmod_poly,fmpq_poly,fmpq,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from sympy import isprime

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors'))
from projection_factors import bivar_factor,CZ
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from field_fmpq import Field
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final'))
from guarded_crt import data,fast_kernel,resultant,direct_residue
from flint import fmpz_mpoly_ctx
C2=fmpz_mpoly_ctx.get(('H','d'),'lex')

def to2(P):
    assert not P.degrees()[2]
    return C2.from_dict({(i,j):v for (i,j,_),v in P.to_dict().items()})
def exact_outer(A,B,fast):
    r=resultant(to2(A),to2(B),fast)
    a=[0]*(r.degrees()[0]+1)
    for (i,j),v in r.to_dict().items():
        assert not j
        a[i]=int(v)
    return fmpz_poly(a)
def mod_outer(A,B,p,fast):
    A,B=to2(A),to2(B)
    v,w=data(A),data(B)
    assert any(x%p for x in v[2][-v[0]-1:])
    assert any(x%p for x in w[2][-w[0]-1:])
    ways=v[0]*w[1]+v[1]*w[0]+1
    c=direct_residue(A,B,p,ways) if fast is None else fast(v,w,p,ways)
    return nmod_poly(c,p)

def reduce_poly(P,L,h,a=None,variable=1):
    K=L.base_field();p=int(K.characteristic())
    hh=[K.one()];aa=[K.one()]
    for j in range(P.degrees()[0]):hh.append(hh[-1]*h)
    if a is not None:
        for j in range(P.degrees()[1]):aa.append(aa[-1]*a)
    out=[K.zero() for _ in range(P.degrees()[variable]+1)]
    for ix,g in P.to_dict().items():
        v=K(int(g)%p)*hh[ix[0]]
        if a is not None:v*=aa[ix[1]]
        out[ix[variable]]+=v
    return L(out)
def monic_receipt(P,p):
    return [int(x.numerator)%p*pow(int(x.denominator)%p,-1,p)%p for x in P.coeffs()]
def qeval(P,F,s,z):
    R=F.trans(CZ.from_dict(P.to_dict()),var=2,values=(1,s))
    t=F.zero
    for r in reversed(R):t=(t*z+r)%F.f
    return t
def main(fast,field_only=False):
    rows,(P1,P2,_,_),F,G,C,Cs,guards=bivar_factor()
    p=100003;assert isprime(p)
    pairs=((G,P1),(G,P2),(P1,P2))
    M=[mod_outer(a,b,p,fast) for a,b in pairs]
    assert [u.degree() for u in M]==[7650,8240,11544]
    if field_only:
        # Explicit partial replay, not an exact leading-degree certificate.
        U=M[0]//nmod_poly([2,1],p)**58
        assert not M[0]%(nmod_poly([2,1],p)**58)
    else:
        A=exact_outer(G,P1,fast)
        assert A.degree()==7650 and M[0]==nmod_poly([int(x)%p for x in A.coeffs()],p)
        X=fmpz_poly([2,1]);k=0
        while True:
            a,b=divmod(A,X)
            if b:break
            A=a;k+=1
        assert k==58 and A.degree()==7592
        U=nmod_poly([int(x)%p for x in A.coeffs()],p)
        assert U.degree()==7592 and U(-2)==84339
        print('exact elimination and guarded leading degree verified, p =',p,flush=True)
    g=U.gcd(M[1]).gcd(M[2])
    assert g.degree()==16

    record=json.loads(Path(__file__).with_name('field_receipt.json').read_text())
    f=fmpq_poly([fmpq(x) for x in record['H']])
    s=fmpq_poly([fmpq(x) for x in record['s']])
    assert f.degree()==16 and f.leading_coefficient()==1 and s.degree()<16
    fn=CZ.from_dict({(i,0,0):int(v) for i,v in enumerate(f.numer().coeffs()) if v})
    E=Field(fn)
    assert E.f==f
    z=(s*s/4)%f
    assert not ((s*s-4*z)%f)
    for a in (G,P1,P2,*rows):
        assert not qeval(a,E,s,z)
    print('exact H/s/z diagonal fibre receipt verified',flush=True)

    fp=fmpz_mod_poly_ctx(p)
    fr=fp(monic_receipt(f,p))
    assert fr.is_irreducible()
    assert g==nmod_poly(monic_receipt(f,p),p)
    K=fq_default_ctx(modulus=fr,var='u')
    L=fq_default_poly_ctx(K)
    h=K.gen()
    sm,zm=[L(monic_receipt(x,p)).evaluate(h) for x in (s,z)]
    srows=[reduce_poly(x,L,h) for x in (G,P1,P2)]
    assert [x.degree() for x in srows]==[37,58,65]
    s0=srows[0].gcd(srows[1]).gcd(srows[2])
    assert s0.degree()==1 and s0.monic()[0]==-sm
    zrows=[reduce_poly(x,L,h,a=sm,variable=2) for x in rows]
    assert [x.degree() for x in zrows]==[7,10,11,10,9]
    z0=zrows[0]
    for t in zrows[1:]:z0=z0.gcd(t)
    assert z0.degree()==1 and z0.monic()[0]==-zm
    print('complete extension-field gcd upper bounds: H 16, s 1, z 1',flush=True)
    print('field-only replay (exact leading certificate not requested)' if field_only
            else 'whole large-factor chart excluded over characteristic zero by a=b',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--fast-library')
    p.add_argument('--field-only',action='store_true')
    a=p.parse_args()
    main(fast_kernel(a.fast_library) if a.fast_library else None,a.field_only)
