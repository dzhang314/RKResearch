#!/usr/bin/env python3
"""Regenerate the exact stripped symmetric Legendre polynomial used by H."""
from importlib.util import module_from_spec, spec_from_file_location
import argparse
from pathlib import Path


def load_primary(path):
    spec=spec_from_file_location('aa_older_primary',path)
    m=module_from_spec(spec); spec.loader.exec_module(m)
    return m


def coefficients(root):
    old=load_primary(root/'strict-sdirk7-native-aa-ingress'/'generate-aa-w-projection.py')
    m=old.load_complete(root)
    _,_,D,_,_=m.projection()
    a,b,z=m.U,m.V,m.Z
    kap=lambda t:1+2*t-t*t
    norm=lambda t:-2+t+4*t*t-t*t*t
    guard=a**3*b**3*kap(a)*kap(b)*norm(a)*norm(b)
    raw=m.front(a,b,m.leg3)*m.front(b,a,m.leg4)+m.front(a,b,m.leg4)*m.front(b,a,m.leg3)
    assert int(raw.content())==32
    assert m.symmetric(raw)==32*m.symmetric(guard)*D
    assert D.degrees()==(11,11,11) and len(D.to_dict())==897
    table={tuple(map(int,key)):int(c) for key,c in D.terms()}
    vals=[[ [table.get((i,w,j),0) for j in range(12)] for i in range(12)] for w in range(12)]
    def trim(l):
        while l and not l[-1]:l.pop()
        return l
    vals=[trim([trim(a) for a in b]) for b in vals]
    print('raw doubled Legendre = 32 u^3 v^3 κu κv du dv D(S,W,z); D degrees (11,11,11) and 897 exact terms')
    return vals


def render(vals):
    s='[\n  '+',\n  '.join(str(x) for x in vals)+'\n]'
    return f'''module

public import SDIRKSevenAAPrimaryCoeffProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def secondaryDCoeffs : List (List (List Int)) :=
  {s}

end RKResearch.Certified.MixedResidue.AAFour
end
'''


def main():
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    data=render(coefficients(a.research.resolve()))
    if a.write:a.write.write_text(data,encoding='utf-8')
    if a.verify:assert a.verify.read_text(encoding='utf-8')==data


if __name__=='__main__':
    main()
