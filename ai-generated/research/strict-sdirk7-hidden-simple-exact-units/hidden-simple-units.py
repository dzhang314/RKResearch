#!/usr/bin/env python3
"""Exact characteristic-zero Q/C1 exclusion for the double pure head, rear Z/G."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import lcm
from pathlib import Path
import json
import sys

Q_SCALE = 5040*36*128*2
C_SCALE = 5040*6*128*2


def context(root):
    sys.path.insert(0, str(root/'strict-sdirk7-eight-real-visible-ghost'))
    sys.path.insert(0, str(root/'strict-sdirk7-eight-real-hidden-head'))
    path = root/'strict-sdirk7-visible-ghost-aa-exact-units'/'ghost-bezout.py'
    spec = spec_from_file_location('direct_ghost_bezout',path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def direct(root, rear):
    flow=context(root)
    from causal import profile, adv, cross
    from solve import al, be, A, z, u, v, s, red, MTAB
    ghost=v**3-4*v**2-v+2
    h=profile('A',u)
    k=profile('Z',v) if rear=='Z' else (1+v,-2-v,s.Integer(1))
    h1,k1=adv(h),adv(k)
    t,l = cross(h,k1),cross(h,k1,1)
    q,c = cross(h1,k1),A*z*l-be*t
    def coefficients(p):
        out=s.Poly(red(s.rem(p.subs(u,al/4),ghost,v)),z,v,be,al,domain=s.QQ)
        cs=[[F(0)]*(6 if rear=='Z' else 18) for _ in range(out.degree(z)+1)]
        for (i,j,k,l),a in out.terms():
            cs[i][6*j+3*k+l]=F(int(a.p),int(a.q))
        return list(map(tuple,cs))
    class HiddenTower(flow.RationalBasis):
        def mul(self,a,b):
            L=self.dim//6
            g=[[F(0)]*6 for _ in range(2*L-1)]
            for j,x in enumerate(a):
                if not x: continue
                for k,y in enumerate(b):
                    if not y: continue
                    xy=x*y
                    t=g[j//6+k//6]
                    for i,p in enumerate(MTAB[j%6][k%6]):
                        if p:t[i]+=p*xy
            for l in range(2*L-2,2,-1):
                for j,p in enumerate(g[l]):
                    g[l-1][j]+=4*p
                    g[l-2][j]+=p
                    g[l-3][j]-=2*p
            return tuple(p for row in g[:L] for p in row)
    K=HiddenTower(6 if rear=='Z' else 18)
    q,c=map(coefficients,(q,c))
    assert (len(q)-1,len(c)-1)==(6,6)
    return K,q,c


def tableau(root,rear):
    K,q,c=direct(root,rear)
    from certify import bezout
    a,b=bezout(K,q,c)
    a=[[x/Q_SCALE for x in row] for row in a]
    b=[[x/C_SCALE for x in row] for row in b]
    n=lcm(*(x.denominator for row in a+b for x in row))
    def col(xs):
        return [[[[int(n*row[6*j+3*k+l]) for l in range(3)]
                   for k in range(2)] for j in range(K.dim//6)] for row in xs]
    return dict(rear=rear, norm=n, qWeight=col(a), cWeight=col(b))


def verify(root,data):
    assert [d['rear'] for d in data]==['Z','G']
    for d in data:
        r=d['rear'];K,q,c=direct(root,r)
        from certify import times,plus
        def read(y,scale):
            assert all(len(col)==K.dim//6 and all(len(w)==2 and
                all(len(a)==3 for a in w) for w in col) for col in y)
            return [tuple(F(scale*x) for w in col for a in w for x in a) for col in y]
        a,b=read(d['qWeight'],Q_SCALE),read(d['cWeight'],C_SCALE)
        n=d['norm']
        assert n>0 and len(a)==len(b)==6
        assert plus(K,times(K,a,q),times(K,b,c))==[(F(n),)+K.zero[1:]]
        print(f'{r}: degrees 6/6, norm digits {len(str(n))}; '
              f'{K.dim}-coordinate characteristic-zero Bézout identity',flush=True)


def emit(data):
    def lean(x):
        if isinstance(x,list):
            return '['+', '.join(map(lean,x))+']'
        return str(x) if x>=0 else f'({x})'
    stub = """module
public import SDIRKSevenHiddenSimpleProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

"""
    for d in data:
        typ='hiddenSimpleExact'+d['rear']
        a,b=[d[k] for k in ('qWeight','cWeight')]
        stub+=f"def {typ} : HiddenSimpleExact where\n"
        stub+=f"  norm := {d['norm']}\n"
        stub+="  qWeight := [\n    "+",\n    ".join(map(lean,a))+"]\n"
        stub+="  cWeight := [\n    "+",\n    ".join(map(lean,b))+"]\n\n"
    return stub+"end RKResearch.Certified.MixedResidue.AAFour\nend\n"


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('root',type=Path)
    p.add_argument('data',type=Path)
    p.add_argument('--emit',type=Path)
    p.add_argument('--generate',action='store_true')
    a=p.parse_args()
    if a.generate:
        d=[tableau(a.root.resolve(),k) for k in 'ZG']
        a.data.write_text(json.dumps(d,separators=(',',':'))+'\n')
    else:
        d=json.loads(a.data.read_text())
    verify(a.root.resolve(),d)
    if a.emit is not None:
        a.emit.write_text(emit(d))

