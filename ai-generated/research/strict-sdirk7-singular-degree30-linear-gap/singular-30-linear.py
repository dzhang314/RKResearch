#!/usr/bin/env python3
"""Check a denominator-free single v read on the singular degree-30 z fields."""
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
import sys
from time import monotonic

r=Path(sys.argv[1])
p=r/'strict-sdirk7-eight-real-singular-ghosts'/'check-singular.py'
spec=spec_from_file_location('sg',p);J=module_from_spec(spec);sys.modules[spec.name]=J
spec.loader.exec_module(J)
s=J.s
z,u,v=J.z,J.u,J.v

def model(front):
    q,p=(s.Poly(f.subs(u,J.U),v,domain=J.K.poly_ring(z)) for f in J.ca(front,'A'))
    assert q.degree()==3 and p.degree()==9
    a=p.prem(q)
    b=q.prem(a)
    assert a.degree()==2 and b.degree()==1
    def get(h,i):
        return s.Poly.from_dict(h.rep.to_dict()[(i,)].to_dict(),z,domain=J.K)
    h=[get(b,i) for i in range(2)]
    e=min(j for f in h for (j,),c in f.terms() if c)
    h=[s.Poly.from_dict({(k-e,):c for (k,),c in f.rep.to_dict().items()},z,domain=J.K) for f in h]
    return h,e

for front,prime in [('Z',23),('A',31)]:
    tick=monotonic()
    r1,skip=model(front)
    assert skip==14 and [k.degree() for k in r1]==[94,94]
    print(front, 'v-linear before reducing z modulus, degrees', [f.degree() for f in r1],
           'paid pure z power',skip,'seconds',round(monotonic()-tick,2),flush=True)
    (_,_,f,Q,P),=[q for q in J.exact_project(front) if q[0]==30]
    F=s.Poly(f.subs(u,J.U),z,domain=J.K)
    a,b=[J.as_u(k.rem(F).as_expr()) for k in r1]
    vals=[]
    roots=[i for i in range(prime) if (i*i-2*i-1)%prime==0]
    assert len(roots)==2
    for i in roots:
        Fp=J.remu(f,i,prime)
        assert Fp.degree()==30 and Fp.LC()==1
        lead, factors=Fp.factor_list()
        assert lead==1 and sum(g.degree()*m for g,m in factors)==30
        repro=s.Poly(lead,z,modulus=prime)
        for h,m in factors:repro*=h**m
        assert repro==Fp
        for p,m in factors:
            E=J.Ext(prime,[int(c) for c in p.all_coeffs()[::-1]])
            x,y=E.root(),E.const(i)
            U,V=[J.eval_scalar(E,t,{z:x,u:y}) for t in (a,b)]
            assert V!=E.zero and E.mul(V,E.inv(V))==E.one
            h=E.mul(E.sub(E.zero,U),E.inv(V))
            q,p=[J.eval_scalar(E,t,{z:x,u:y,v:h}) for t in (Q,P)]
            assert q==p==E.zero
            assert J.square_gate(front,E,y,x,h)=='paid pass'
            vals.append((i,E.n,'valid both; nonzero square and guards'))
    assert [n for _,n,_ in vals]==([30,30] if front=='Z' else [1,6,23,3,12,15])
    print(front,'degree30 exact residue field inventory:',vals,flush=True)
