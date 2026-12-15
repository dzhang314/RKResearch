#!/usr/bin/env python3
"""Exclude second live 1 or C when the missing doubled label c=b."""
from math import isqrt
from pathlib import Path
from runpy import run_path

import sympy as sp

assert __debug__
base=Path(__file__).resolve().parent
# The provider places its own candidate replay under the __main__ guard.
prior=run_path(str(base/"sdirk16-weak-mean-nonproportional-first-one-terminal.py"))
Ball,zero,one,det,head=(prior[n] for n in ("Ball","zero","one","det","head"))
cover,quadratics,separate=(prior[n] for n in ("cover","quadratics","separate"))
musym,evsym,mu,ev,terminal_gates=(prior[n] for n in ("musym","evsym","mu","ev","terminal_gates"))

y,c,C,z=sp.symbols("y c C z")
rows=[musym(y),musym(c),evsym(y),evsym(c)]
N=[sp.factor(sp.Matrix.vstack(*[musym(z) if j==i else f
                                for j,f in enumerate(rows)]).det()) for i in range(4)]
ku=6*(y**3/3-(c+C)*y*y/2+c*C*y-(y-c)*(y-C))
kd=c*c*(3*C-c)
common=c*c*(y-c)**2*(z-y)*(z-c)/24
G,H=[sp.Poly(sp.cancel(f/common),c,C,y,z,domain=sp.ZZ).as_expr()
     for f in (N[0]*ku*(z-y)+N[1]*(z-c)*kd,N[3]*kd+N[2]*ku)]
relation=C*C-4*C+2
B=y*y-(3*C+3)*y+3*C
coll=y+2*C-6
reduce_C=lambda f:sp.rem(f,relation,C)
reduce_B=lambda f:reduce_C(sp.rem(f,B,y))

def at(f,y0,c0,C0):
    return sum((int(v.p)*one/int(v.q))*y0**i*c0**j*C0**k
               for (i,j,k),v in sp.Poly(f,y,c,C).terms())

def coeff(f,variable,y0,c0,C0):
    p=sp.Poly(f,variable)
    return [at(p.nth(j),y0,c0,C0) for j in range(p.degree()+1)]

rt=isqrt(2*Ball.unit**2)
assert rt*rt<2*Ball.unit**2<(rt+1)**2
root2=Ball(rt,rt+1)
counts=[]
for node in (sp.S.One,C):
    g,h=[reduce_C(f.subs(z,node)) for f in (G,H)]
    assert sp.degree(g,c)==sp.degree(h,c)==2
    cg,ch=[sp.Poly(f,c).nth(2) for f in (g,h)]
    lin=reduce_C(ch*g-cg*h)
    assert sp.degree(lin,c)==1
    e=reduce_B(lin)
    assert reduce_B(e.subs(c,3*C))==0
    assert sp.resultant(relation,reduce_C(sp.resultant(sp.Poly(e,c).nth(1),B,y)),C)!=0
    div=y**4*B
    if node==C:
        e=reduce_C(lin.subs(y,6-2*C))
        assert reduce_C(e.subs(c,6-2*C))==0
        assert sp.resultant(relation,sp.Poly(e,c).nth(1),C)!=0
        div*=coll**2
    p,rem=sp.div(reduce_C(sp.resultant(g,h,c)),div,y)
    assert reduce_C(rem)==0
    p=reduce_C(p)
    assert sp.degree(p,y)==(6 if node==1 else 5)
    for C0 in (2-root2,2+root2):
        z0=one if node==1 else C0
        boxes=accepted=0
        for y0 in cover(coeff(p,y,zero,zero,C0),depth=86):
            boxes+=1
            for c0 in quadratics(*coeff(h,c,y0,zero,C0)):
                if not at(g,y0,c0,C0).contains0():
                    continue
                for v in (y0,y0-one,y0-C0,y0-c0,c0,c0-one,c0-C0,3*C0-c0):
                    separate(v)
                mat=[mu(y0),mu(c0),ev(y0),ev(c0)]
                D=separate(det(mat))
                n1=det([mat[0],mu(z0),mat[2],mat[3]])
                ky=separate(at(ku,y0,c0,C0)/at(kd,y0,c0,C0))
                kz=-n1*(y0-c0)/separate(D*(z0-y0))
                m,n=terminal_gates(y0,z0,c0,ky,kz)
                assert all(min(abs(w.lo),abs(w.hi))>Ball.unit
                           for w in (separate(m),separate(n)))
                accepted+=1
        counts.append((boxes,accepted))
assert counts==[(4,4),(2,2),(3,3),(1,1)]
print("Second-live old 1 or C: ten guarded frames; both terminal gates excluded.")
