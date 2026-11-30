#!/usr/bin/env python3
"""Independent modular and rational checks on the fixed anchored quintics."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

D = (1,-27,225,-825,1485,-1287,429)
places = {
    1237: ((184,435,507,731,803,1054),(708,207),(650,915)),
    202751: ((8122,39185,86172,116580,163567,194630),(43408,68561),(81736,72054)),
}

def cpoly(roots, p):
    f=[1]
    for a in roots:
        f=[(u+v)%p for u,v in zip([(-a*t)%p for t in f]+[0], [0]+f)]
    return f
def modular(f,a,k,p):
    return sum(t*pow(a,j+k+1,p)*pow(j+k+1,-1,p) for j,t in enumerate(f))%p
def rational(roots,a,k):
    n=len(roots)
    return sum(F((-1)**i*sum(map(prod,combinations(roots,i)))*a**(n-i+k+1),
                 n-i+k+1) for i in range(n+1))
def red(f,p):
    return f.numerator*pow(f.denominator,-1,p)%p
for p,(roots,expect,cleared) in places.items():
    assert len(roots)==len(set(roots))==6 and all(p%i for i in range(2,isqrt(p)+1))
    assert all(roots) and [(429*t)%p for t in cpoly(roots,p)] == [t%p for t in D]
    actual,actual_clear,counts=[],[],[]
    for affine in [False,True]:
        residues,cs=[],[]
        for a in roots:
            rest=tuple(t for t in roots if t!=a)
            for sub in combinations(rest,3 if affine else 4):
                f=(0,)+sub
                cs1=[modular(cpoly(f,p),a,j,p) for j in range(3)]
                fc=[rational(f,a,j) for j in range(3)]
                assert cs1==[red(w,p) for w in fc]
                val=(cs1[0]*cs1[2]-cs1[1]**2)%p if affine else cs1[0]
                r=fc[0]*fc[2]-fc[1]**2 if affine else fc[0]
                r*=840**(2 if affine else 1)
                assert val and r.denominator==1
                residues.append(val); cs.append(r.numerator%p)
        counts.append(len(residues))
        actual.append(prod(residues)%p); actual_clear.append(prod(cs)%p)
    assert counts==[30,60] and tuple(actual)==expect and tuple(actual_clear)==cleared
    print(f"p={p} raw {actual}, cleared {actual_clear}, counts {counts}; modular/Fraction agree")
