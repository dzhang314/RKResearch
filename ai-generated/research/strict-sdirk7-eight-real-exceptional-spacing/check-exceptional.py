#!/usr/bin/env python3
"""Exact projection and unit-lift residue gates for arithmetic spacings 1 and 2."""
from functools import cache
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import resource
import sys
import time
import warnings
import sympy as s
from sympy.utilities.exceptions import SymPyDeprecationWarning

p0=Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-endpoint-match'/'check-endpoint-match.py'
sp=spec_from_file_location('prior_end',p0)
em=module_from_spec(sp); sys.modules[sp.name]=em; sp.loader.exec_module(em)
from prior_end import ca, z, u, v, l3, l4, profile, remu, coeffAt, factors_checked, pencil_matrix, rank_rows
warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)


def primitive(q,*t):
    return s.Poly(q,*t,domain=s.QQ).clear_denoms()[1].primitive()[1]


def polynomial(coeff,x):
    return sum(c*x**i for i,c in enumerate(coeff))


def border(a,b,j):
    rows=[]
    for i in range(3):
        x=1+i*a; h=polynomial(profile('A',a),x); k=polynomial(profile('A',b),z-x)
        rows.append([h*h,h*k,(l3 if j==3 else l4)(x)])
    return s.expand(s.Matrix(rows).det(method='domain-ge'))


@cache
def projection(a):
    h,_=ca('A','A'); Q0=primitive(h.subs(u,a),v,z)
    k=min(deg[1] for deg,c in Q0.terms()); assert k==int(a==1)
    Q=Q0.exquo(s.Poly(z**k,v,z))
    a3,a4=[border(a,v,j) for j in (3,4)]
    b3,b4=[border(v,a,j) for j in (3,4)]
    D0=primitive(a3*b4+a4*b3,v,z)
    allowed=v**3*(1+2*v-v*v)*(-2+v+4*v*v-v**3)*(v-2)**(2*int(a==2))
    D=D0.exquo(s.Poly(allowed,v,z))
    assert (Q.degree(v),Q.degree(z))==(3,4)
    assert (D.degree(v),D.degree(z))==((11,10) if a==1 else (9,6))
    R=primitive(s.resultant(Q.as_expr(),D.as_expr(),z),v)
    assert R.degree()==(74 if a==1 else 54)
    shift=v**2*(v-1)**4*(v-2)**5 if a==1 else (v-1)**2*(v-2)
    W=R.exquo(s.Poly(shift,v)); assert W.degree()==(63 if a==1 else 51)
    assert W.gcd(W.diff()).degree()==0
    q1,d1=[primitive(a0.as_expr().subs(v,3-a),z) for a0 in (Q,D)]
    assert q1.gcd(d1).degree()==0
    return Q,D,W


def lift(a,prime):
    Q,D,V=projection(a); F=remu(V.as_expr().subs(v,z),0,prime)
    assert F.degree()==V.degree()
    listed=sorted((g.degree(),k) for g,k in F.factor_list()[1]); parts=[]
    for E in factors_checked(F,prime):
        Vr=E.root(); Ur=E.const(a)
        A,B=(coeffAt(H.as_expr(),z,{v:Vr},E) for H in (Q,D))
        assert len(A)==5 and A[-1]!=E.zero
        g=E.gcd(A,B); assert len(g)==2 and g[1]==E.one
        Z=E.sub(E.zero,g[0]); assert Z!=E.zero
        M=pencil_matrix(E,Ur,Vr,Z); assert M is not None
        r=rank_rows(E,[row+[E.zero]*(3-len(row)) for row in M]); assert r==3
        parts.append((E.n,r))
    want=[1,1,1,2,5,21,31] if a==1 else [2,2,22,25]
    assert sorted(n for n,_ in parts)==want
    assert sum(n*k for n,k in listed)==V.degree()
    print(f'u={a}: degree-{V.degree()}, full F{prime} factors (degree,multiplicity)={listed}; joint pencil ranks={parts}')


if __name__=='__main__':
    tic=time.monotonic()
    for a in (1,2):lift(a,11)
    print(f'both exceptional pairs exact gcd 1; passed in {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB maximum resident')
