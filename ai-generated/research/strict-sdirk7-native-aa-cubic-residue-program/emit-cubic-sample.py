#!/usr/bin/env python3
from ast import literal_eval
import argparse, json, re
from pathlib import Path
from flint import nmod_poly
arg=argparse.ArgumentParser()
arg.add_argument('spectral',type=Path)
arg.add_argument('tower',type=Path)
arg.add_argument('--verify',type=Path)
arg.add_argument('--write',type=Path)
a=arg.parse_args()
rs=re.findall(r'def spectral101Entry(\d+) : Spectral101Entry :=\s+⟨(\d+),\s+(\[[\d, ]+\]),\s+(\[[\d, ]+\]),',a.spectral.read_text())
assert len(rs)==17
cert=json.loads(a.tower.read_text())
p=lambda c:nmod_poly(c,101)
out='''module
public import SDIRKSevenNormalizedVector

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Compact samples for the two degree-one spectral components. The
same executable identity can take a higher-degree coefficient quotient. -/
structure CubicResidueWitness where
  qLeadInv : String
  kInverse : List String

'''
for j in range(2):
    q,deg,lb,za=rs[j]
    n=int(deg); assert n==1 and cert[j]['factor']==int(q)==j
    modulus=p([-x for x in literal_eval(lb)]+[1])
    z=p(literal_eval(za))
    v=p([])
    for r in reversed(cert[j]['iQ']):
        v=(p(list(bytes.fromhex(r)))+z*v)%modulus
    data=bytes([int(v[k]) for k in range(n)]).hex()
    out+=f'def cubicWitness{j} : CubicResidueWitness := ⟨{json.dumps(data)}, {json.dumps(cert[j]["kInv"])}⟩\n'
out+='\nend RKResearch.Certified.MixedResidue.AAFour\nend\n'
if a.write:a.write.write_text(out)
if a.verify:assert a.verify.read_text()==out
