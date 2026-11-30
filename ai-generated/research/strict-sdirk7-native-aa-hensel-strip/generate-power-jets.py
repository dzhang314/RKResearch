#!/usr/bin/env python3
"""Regenerate small monic exceptional jets and independently replay F and norm H."""
import argparse
import importlib.util
from itertools import permutations
from pathlib import Path
import sys
from flint import fmpq_poly, fmpq

POINTS={1:(6,2,False),4:(5,2,True),0:(40,4,False)}


def module(path):
    s=importlib.util.spec_from_file_location('aa_complete_power_jets',path)
    m=importlib.util.module_from_spec(s);sys.modules[s.name]=m;s.loader.exec_module(m)
    return m


def coefficient(p,i):
    return p[i] if i<=p.degree() else fmpq(0)


def reconstruct(old,F,H,tag):
    e,r,rev=POINTS[tag]
    f,h=[old.shift_outer(p,tag,e,rev) for p in (F,H)]
    zr=fmpq_poly([0]*r+[1]); zero=fmpq_poly();one=fmpq_poly([1])
    leadinverse=old.truncated_inverse(f[-1],e)
    normalized=[(c*leadinverse).truncate(e) for c in f]
    k=[fmpq_poly([coefficient(c,i) for c in normalized]) for i in range(e)]
    F0=k[0]; B0,rem=divmod(F0,zr)
    assert not rem and coefficient(B0,0)
    bi=old.truncated_inverse(B0,r)
    U,V=[zr],[B0]
    for i in range(1,e):
        delta=k[i]-sum((U[j]*V[i-j] for j in range(1,i)),zero)
        u=(delta*bi)%zr
        v,left=divmod(delta-u*B0,zr)
        assert not left and u.degree()<r
        U.append(u); V.append(v)
    for i in range(e):assert sum((U[j]*V[i-j] for j in range(i+1)),zero)==k[i]
    neg=[fmpq_poly([-coefficient(c,j) for c in U]) for j in range(r)]
    # Separate evaluation of the UNNORMALIZED original reads in the full
    # rank-r quotient over Q[T]/T^e. The coefficient tape does exactly this.
    def tick(p):
        top=p[-1]
        return [(c+top*d).truncate(e) for c,d in zip([zero]+p[:-1],neg)]
    def val(rows):
        v=[zero]*r
        for c in reversed(rows):
            v=tick(v); v[0]+=c
        return v
    assert all(not c for c in val(f))
    M=[val(h)]
    for _ in range(1,r):M.append(tick(M[-1]))
    det=zero
    for p in permutations(range(r)):
        x=one
        for i,j in enumerate(p):x=(x*M[i][j]).truncate(e)
        inv=sum(p[i]>p[j] for i in range(r) for j in range(i+1,r))
        det+=(-1 if inv%2 else 1)*x
    assert not det
    old.norm_jet(F,H,tag,e,r,rev)
    out=[[coefficient(c,j) for j in range(e)] for c in neg]
    print(f'exact S={tag}, length {e}, rank {r}, reciprocal={rev}: literal F zero and independent norm H zero; max fraction digits {max(len(str(c.numerator))+len(str(c.denominator)) for a in out for c in a)}',flush=True)
    return out


def lean(tag,out):
    def row(cs):return '['+', '.join(f'mkRat ({c.numerator}) {c.denominator}' for c in cs)+']'
    return '''module
public import Init.Data.Rat

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Literal NEGATIVE lower coefficients of a small monic factor. Rows
are ascending in the root and in the Taylor parameter. -/
'''+f'def hensel{tag}NegLower : List (List Rat) := [\n  '+',\n  '.join(map(row,out))+''']

end RKResearch.Certified.MixedResidue.AAFour
end
'''

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('research',type=Path)
    p.add_argument('--tag',type=int,choices=POINTS,required=True)
    p.add_argument('--write',type=Path);p.add_argument('--verify',type=Path)
    a=p.parse_args(); src=a.research.resolve()/'strict-sdirk7-eight-complete'
    sys.path.insert(0,str(src)); m=module(src/'check-complete.py'); _,_,_,F,H=m.projection()
    out=lean(a.tag,reconstruct(m,F,H,a.tag))
    if a.write:a.write.write_text(out)
    if a.verify:assert a.verify.read_text()==out
