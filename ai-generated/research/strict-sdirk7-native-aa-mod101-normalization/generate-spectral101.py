#!/usr/bin/env python3
"""Certified normalized mod-101 spectral projection data, computed independently."""
import argparse, importlib.util, json, sys
from pathlib import Path
from flint import nmod_mpoly_ctx, nmod_poly, nmod_mat, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

P=101

def exact(research):
    src=research/'strict-sdirk7-eight-complete'
    sys.path.insert(0,str(src))
    s=importlib.util.spec_from_file_location('complete_aa_mod101',src/'check-complete.py')
    m=importlib.util.module_from_spec(s);sys.modules[s.name]=m;s.loader.exec_module(m)
    _,_,_,F,H=m.projection()
    return m,F,H


def tapes(research):
    old,F,H=exact(research)
    from geometry import field_coefficients, ALL_DEGREES
    C=nmod_mpoly_ctx.get(('s','w','z'),P,ordering='lex')
    toP=lambda cs: nmod_poly([int(x) for x in cs],P)
    X=toP([0,1]); P1=toP([1]); full_poly=toP([])
    f,h=[C.from_dict(T.to_dict()) for T in (F,H)]
    J=f.resultant(h,'z'); d=J.to_dict()
    assert J.degrees()==(1818,0,0)
    full_poly=toP([d.get((i,0,0),0) for i in range(1819)])
    G=X**40*(X-1)**6*(X-3)**10*(X-4)**5
    res,rem=divmod(full_poly,G); assert not rem and res.degree()==1757
    lc,fs=res.factor(); lc=int(lc); assert lc!=0
    polys=sorted((q for q,e in fs),key=lambda q:(q.degree(),tuple(int(x) for x in q.coeffs())))
    assert all(e==1 for _,e in fs) and [q.degree() for q in polys]==ALL_DEGREES
    def inv(a,q):
        g,ab,_=a.xgcd(q)
        assert g==P1 and (a*ab)%q==P1
        return ab%q
    def vec(q,n): return [int(q[i]) for i in range(n)]
    def ev(poly,z,modulus):
        a=toP([])
        for c in reversed(poly):a=(a*z+c)%modulus
        return a
    facs=[]
    PF=P1
    ctx=fmpz_mod_poly_ctx(P)
    for q in polys:
        n=q.degree(); Q=ctx([int(x) for x in q.coeffs()]); assert Q.is_irreducible()
        ff=fq_default_ctx(modulus=Q,fq_type='FQ_NMOD',check_modulus=False)
        B=fq_default_poly_ctx(ff)
        E=ff.gen()
        fz,hz=[field_coefficients(B,T,2) for T in (f,h)]
        assert fz.degree()==30 and hz.degree()==92
        g=fz.gcd(hz); assert g.degree()==1 and g[1].is_one()
        Z=-g[0]
        # Read the same specialization a second way, in the whole quotient.
        z=toP(Z.polynomial().coeffs())
        ss=[X**j%q for j in range(34)]
        def cols(T):
            rr=[toP([]) for _ in range(T.degrees()[2]+1)]
            for (i,j,k),c in T.terms():
                assert j==0
                rr[k]+=ss[i]*int(c)
            return [a%q for a in rr]
        HH=cols(h)
        assert not ev(cols(f),z,q) and not ev(HH,z,q)
        if n==1012:
            powers=[P1]
            for _ in range(10):powers.append(powers[-1]*z%q)
            lo,hi=ev(HH[:50],z,q),ev(HH[50:],z,q)
            assert not (lo + pow(powers[10],5,q)*hi)%q
            large_data=[vec(a,n) for a in powers+[lo,hi]]
        # The Euclidean rank-one selector is still available for a later joint tape.
        z_gcd,U,V=fz.xgcd(hz)
        assert z_gcd==g and U*fz+V*hz==g
        facs.append((n,vec(-q,n),vec(z,n),vec(inv(G,q),n),vec(inv(PF,q),n)))
        PF*=q
        print(f'degree {n}: exact linear F/H selector, G unit, prefix unit',flush=True)
    assert PF*lc==res
    # A separate nonsingular specialization, using the exact literal Sylvester orientation.
    sample=next(a for a in range(2,101) if int(res(a)) and int(G(a)) and all(toP(old.specialize(T,a).coeffs()).degree()==n for T,n in ((F,30),(H,92))))
    sa,sb=[toP(old.specialize(T,sample).coeffs()) for T in (F,H)]
    assert (sa.degree(),sb.degree())==(30,92)
    d,e=30,92
    A=nmod_mat([[int((sb if r<d else sa)[j-(r if r<d else r-d)]) if (r if r<d else r-d)<=j<=(r if r<d else r-d)+(e if r<d else d) else 0 for j in range(d+e)] for r in range(d+e)],P)
    C=A.inv()
    I=nmod_mat([[int(i==j) for j in range(d+e)] for i in range(d+e)],P)
    assert A*C==I
    assert int(A.det())==int(full_poly(sample))
    assert (lc*int(PF(sample))*int(G(sample)))%P==int(A.det())
    print(f'R/G LC={lc}; degree {PF.degree()}, sample S={sample}, actual determinant {A.det()} and full inverse replay',flush=True)
    return facs,vec(PF,1758),sample,[[int(C[i,j]) for j in range(d+e)] for i in range(d+e)],large_data

PREFIX='''module
public import SDIRKSevenAAPrimaryCoeffData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

'''
SUFFIX='''
end RKResearch.Certified.MixedResidue.AAFour
end
'''

def emit(facs,monic,sample,inv,large_data):
    a=PREFIX+'''/-- The monic modulus is `X^degree - low`. Vectors are ascending. -/
structure Spectral101Entry where
  degree : Nat
  low : List Nat
  z : List Nat
  maskInv : List Nat
  prefixInv : List Nat

'''
    for i,(n,rel,z,gi,pi) in enumerate(facs):
        a+=f'def spectral101Entry{i} : Spectral101Entry :=\n  ⟨{n},\n   {rel},\n   {z},\n   {gi},\n   {pi}⟩\n\n'
    a+='def spectral101Entries : List Spectral101Entry :=\n  ['+', '.join(f'spectral101Entry{i}' for i in range(len(facs)))+']\n\n'
    a+=f'def spectral101Monic : List Nat := {monic}\n'
    a+=SUFFIX
    b=PREFIX+f'def spectral101Sample : Nat := {sample}\n\n'
    b+='def spectral101SampleInverseRows : List String := [\n  '+',\n  '.join(json.dumps(''.join(f'{a:03d}' for a in row)) for row in inv)+']\n'
    b+=SUFFIX
    c=PREFIX+"/-- Fixed-width decimal residues: powers 0 to 10 and the two rear blocks. -/\n"
    c+='def spectral101LargeRows : List String := [\n  '+',\n  '.join(json.dumps(''.join(f'{a:03d}' for a in row)) for row in large_data)+']\n'
    c+=SUFFIX
    return a,b,c

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('research',type=Path);p.add_argument('--write',type=Path);p.add_argument('--verify',type=Path)
    a=p.parse_args();A,B,C=emit(*tapes(a.research.resolve()))
    for name,data in [('SDIRKSevenAASpectral101Data.lean',A),('SDIRKSevenAASpectral101SampleData.lean',B),('SDIRKSevenAASpectral101LargeData.lean',C)]:
        if a.write:(a.write/name).write_text(data)
        if a.verify:assert (a.verify/name).read_text()==data
