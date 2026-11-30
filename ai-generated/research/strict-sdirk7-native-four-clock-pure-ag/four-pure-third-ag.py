#!/usr/bin/env python3
"""Direct exact D/Q unit for at most four clocks, pure third row, rear G."""
from pathlib import Path
from argparse import ArgumentParser
from importlib.util import spec_from_file_location,module_from_spec
from functools import lru_cache
from math import lcm
from itertools import product
from flint import fmpq,fmpq_mat
import sys,json


def setup(R):
    p=R/'strict-sdirk7-eight-real-four-clocks'/'check-four-clocks.py'
    spec=spec_from_file_location('four_model',p)
    H=module_from_spec(spec);sys.modules[spec.name]=H;spec.loader.exec_module(H)
    s=H.s;z,u,v=H.z,H.u,H.v
    a=s.symbols('a')
    ha=a**3-12*a*a+12*a+32
    jb=H.J
    h,k=H.profile('A',u),(1+v,-2-v,s.Integer(1))
    Q=H.cross(H.adv(h),H.adv(k))*5040*36*128*2
    B=[a**i*v**j for j in range(3) for i in range(3)]
    def red(x):return s.rem(s.rem(x,ha,a),jb,v)
    def vec(x):return [int(s.Poly(red(x),v,a).coeff_monomial(t)) for t in B]
    mt=[[[(k,w) for k,w in enumerate(vec(b*c)) if w] for c in B] for b in B]
    class K:
        zero=(fmpq(0),)*9
        one=(fmpq(1),)+zero[1:]
        def add(self,x,y):return tuple(a+b for a,b in zip(x,y))
        def sub(self,x,y):return tuple(a-b for a,b in zip(x,y))
        def norm(self,x):
            x=list(x)
            while x and not any(x[-1]):x.pop()
            return x
        def mul(self,x,y):
            o=[fmpq(0) for _ in range(9)]
            for i,c in enumerate(x):
                if not c:continue
                for j,d in enumerate(y):
                    if not d:continue
                    e=c*d
                    for k,n in mt[i][j]:o[k]+=n*e
            return tuple(o)
        @lru_cache(None)
        def inv(self,x):
            cols=[self.mul(x,tuple(fmpq(int(i==j)) for i in range(9))) for j in range(9)]
            M=fmpq_mat([[cols[j][i] for j in range(9)] for i in range(9)])
            b=M.solve(fmpq_mat([[int(i==0)] for i in range(9)]))
            return tuple(b[i,0] for i in range(9))
    k=K()
    def cols(x):
        p=s.Poly(red(x.subs(u,a/4)),z,v,a,domain=s.QQ)
        rows=[list(k.zero) for _ in range(p.degree(z)+1)]
        for (i,j,m),c in p.terms(): rows[i][j*3+m]=fmpq(int(c.p),int(c.q))
        return list(map(tuple,rows))
    return k, cols(H.D), cols(Q)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('root',type=Path)
    p.add_argument('data',type=Path)
    p.add_argument('--generate',action='store_true')
    p.add_argument('--emit',type=Path)
    a=p.parse_args()
    k,d,q=setup(a.root.resolve())
    assert len(d)==len(q)==7
    from certify import bezout,plus,times
    if a.generate:
        U,V=bezout(k,d,q)
        n=lcm(*(int(c.denominator) for r in U+V for c in r))
        x=dict(norm=n,dWeight=[[int(c*n) for c in r] for r in U],
                     qWeight=[[int(c*n) for c in r] for r in V])
        a.data.write_text(json.dumps(x,separators=(',',':'))+'\n')
    else: x=json.loads(a.data.read_text())
    n=x['norm']
    U,V=([tuple(fmpq(j) for j in r) for r in x[t]] for t in ('dWeight','qWeight'))
    assert n>0 and len(U)==len(V)==6
    assert plus(k,times(k,d,U),times(k,q,V))==[(fmpq(n),)+k.zero[1:]]
    print('four-live pure-third A/G, exact degree-six D/Q cofactor; norm digits',len(str(n)))
    if a.emit:
        def le(x):
            if isinstance(x,list):return '['+', '.join(map(le,x))+']'
            return str(x) if x>=0 else '('+str(x)+')'
        o=['module','public import SDIRKSevenFourClockPureAGProgram','','@[expose] public section',
           'namespace RKResearch.Certified.MixedResidue.AAFour','','def pureAGExact : PureAGCertificate where',
           '  norm := '+le(x['norm'])]
        for name in ('dWeight','qWeight'):
            rows=[[r[i:i+3] for i in (0,3,6)] for r in x[name]]
            o+=['  '+name+' := [', '    '+',\n    '.join(map(le,rows))+']']
        o+=['','end RKResearch.Certified.MixedResidue.AAFour','end','']
        a.emit.write_text('\n'.join(o))
