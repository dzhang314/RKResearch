#!/usr/bin/env python3
"""Interpolate the stored complete local inverses in the literal cubic U."""
from argparse import ArgumentParser
import json
from pathlib import Path
from flint import nmod_poly

def generate(cert):
    p=cert['prime']; rows=cert['rows']
    xs=[r['u'] for r in rows]
    assert p==149 and xs==[31,52,69]
    L=[]
    for x in xs:
        r=nmod_poly([1],p)
        for y in xs:
            if y!=x:r=r*nmod_poly([-y,1],p)*pow(x-y,-1,p)
        L.append(r)
    def asc(t):
        return [int(t[i]) for i in range(3)]
    def read(vs):
        k=nmod_poly([],p)
        for w,l in zip(vs,L):k+=w*l
        assert k.degree()<3 and [int(k(x)) for x in xs]==[w%p for w in vs]
        return asc(k)
    a=read([pow(r['f'][30],-1,p) for r in rows])
    def inv(n):
        # The native cubic Bezout determinant has the negative
        # orientation of the FLINT resultant for these two polynomials.
        b=[r[n]+[0]*(30-len(r[n])) for r in rows]
        return [read([-v for v in vv]) for vv in zip(*b)]
    g=inv('rankInv'); d=inv('doubleInv')
    parts=["module","public import Init","", "@[expose] public section",
           "namespace RKResearch.Certified.MixedResidue.AAFour", ""]
    for name,val,kind in [('thirdUInvData',a,'List Nat'),
                          ('thirdRankInvData',g,'List (List Nat)'),
                          ('thirdDoubleInvData',d,'List (List Nat)')]:
        parts += [f'def {name} : {kind} :=', '  '+json.dumps(val), '']
    parts += ['end RKResearch.Certified.MixedResidue.AAFour','end','']
    return '\n'.join(parts)

if __name__=='__main__':
    p=ArgumentParser(); p.add_argument('cert',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--verify',action='store_true')
    a=p.parse_args();t=generate(json.loads(a.cert.read_text()))
    if a.verify: assert t==a.out.read_text()
    else: a.out.write_text(t)
