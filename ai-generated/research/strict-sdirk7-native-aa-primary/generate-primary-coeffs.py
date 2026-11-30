#!/usr/bin/env python3
"""Emit the exact integer bivariate primary projection coefficient table."""
from importlib.util import module_from_spec, spec_from_file_location
import argparse
from pathlib import Path


def render(root):
    path=root/'strict-sdirk7-native-aa-ingress'/'generate-aa-w-projection.py'
    spec=spec_from_file_location('strict_sdirk7_exact_sym_primary',path)
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    _,_,F,scale=m.data(root)
    assert scale==48 and F.degrees()==(9,0,30)
    ds={tuple(map(int,e)):int(c) for e,c in F.terms()}
    rows=[str([ds.get((i,0,j),0) for j in range(31)]) for i in range(10)]
    txt='[\n  '+',\n  '.join(rows)+'\n]'
    return f'''module

public import SDIRKSevenAAFourFiniteData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def primaryFCoeffs : List (List Int) :=
  {txt}

end RKResearch.Certified.MixedResidue.AAFour
end
'''


def main():
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    text=render(a.research.resolve())
    if a.write:a.write.write_text(text,encoding='utf-8')
    if a.verify:assert a.verify.read_text(encoding='utf-8')==text


if __name__=='__main__':
    main()
