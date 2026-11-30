#!/usr/bin/env python3
"""Direct characteristic-zero four-clock Z/G certificate Q(z,v), D(z,v)."""
from argparse import ArgumentParser
from importlib.util import module_from_spec,spec_from_file_location
from math import lcm
from pathlib import Path
import json,sys


def setup(root):
    p=root/'strict-sdirk7-eight-real-four-clocks'/'check-four-clocks.py'
    spec=spec_from_file_location('four_clock_model',p)
    H=module_from_spec(spec)
    sys.modules[spec.name]=H
    spec.loader.exec_module(H)
    R=H.s
    a=R.CRootOf(H.J,H.v,2)
    K=R.QQ.algebraic_field(a)
    Q=H.cross(H.adv(H.profile('Z',H.u)), H.adv((1+H.v,-2-H.v,R.Integer(1))))
    # Use the original beta form, not the prior finite solver's
    # independently cleared scalar normalization. D is already cleared.
    D=R.Poly(H.D.subs(H.v,a),H.z,domain=K)
    Q=R.Poly((5040*36*4*Q).subs(H.v,a),H.z,domain=K)
    assert Q.nth(0)!=0 and D.degree()==Q.degree()==6
    return H,K,D,Q


def emit(d):
    def lean(a):
        if isinstance(a,list):return '['+', '.join(map(lean,a))+']'
        return str(a) if a>=0 else f'({a})'
    return """module
public import SDIRKSevenFourClockGZProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def fourClockGZExact : FourClockGZCertificate where
  norm := """+str(d["norm"])+"""
  dWeight := """+lean(d["dWeight"])+"""
  qWeight := """+lean(d["qWeight"])+"""

end RKResearch.Certified.MixedResidue.AAFour
end
"""


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('root',type=Path)
    p.add_argument('data',type=Path)
    p.add_argument('--emit',type=Path)
    p.add_argument('--generate',action='store_true')
    a=p.parse_args()
    H,K,D,Q=setup(a.root.resolve())
    if a.generate:
        U,V,G=D.gcdex(Q)
        assert G==1
        # The basis here is literally [1,v,v²] in the order used by Lean.
        def cs(F):
            out=[]
            for r in F.rep.to_list()[::-1]:
                c=r.to_list()[::-1]
                out.append(c+[K.dom.zero]*(3-len(c)))
            return out
        up,vp=cs(U),cs(V)
        n=lcm(*(int(j.denominator) for arr in (up,vp) for r in arr for j in r))
        d=dict(norm=n,dWeight=[[int(j*n) for j in r] for r in up],
              qWeight=[[int(j*n) for j in r] for r in vp])
        a.data.write_text(json.dumps(d,separators=(',',':'))+'\n')
    else: d=json.loads(a.data.read_text())
    def load(P):
        root=K.unit
        return H.s.Poly.from_dict({(i,):K.convert(A)+K.convert(B)*root+K.convert(C)*root**2
            for i,(A,B,C) in enumerate(P)},H.z,domain=K)
    U,V=load(d['dWeight']),load(d['qWeight'])
    n=d['norm']
    assert n>0 and D*U+Q*V==n
    assert U.degree()==V.degree()==5
    print('exact four-clock Z/G, degree-6 D/Q coprime; integer norm digits',len(str(n)))
    if a.emit:a.emit.write_text(emit(d))
