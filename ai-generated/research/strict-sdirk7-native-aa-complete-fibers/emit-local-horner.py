#!/usr/bin/env python3
"""Portable variable-width data transcribed from the frozen exact witnesses."""
from argparse import ArgumentParser
from ast import literal_eval
import json, re
from pathlib import Path
from flint import nmod_poly

GROUPS={
    'Small': list(range(9)),
    'MedA': [9,10,11],
    'MedB': [12,13],
    'D175': [14],
    'D283': [15],
    'D1012': [16],
}
def emit(spectral,fixture):
    pat=r'def spectral101Entry(\d+) : Spectral101Entry :=\s+⟨(\d+),\s+(\[[\d, ]+\]),\s+(\[[\d, ]+\]),'
    rows=re.findall(pat,spectral.read_text())
    data=json.loads(fixture.read_text())
    assert len(rows)==len(data)==17
    head='''module
public import SDIRKSevenAALocalHornerProgram
public import SDIRKSevenAACubicResidueProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

'''
    tail='''
end RKResearch.Certified.MixedResidue.AAFour
end
'''
    emit={}
    def P(xs):return nmod_poly(xs,101)
    for group,indices in GROUPS.items():
        s=head
        for j in indices:
            item=data[j]; rid,n,low,z=rows[j]; n=int(n)
            assert j==int(rid)==item['factor'] and n==item['width']
            mod=P([-x for x in literal_eval(low)]+[1]); zs=P(literal_eval(z))
            qv=P([])
            for v in reversed(item['iQ']):
                qv=(P(list(bytes.fromhex(v)))+zs*qv)%mod
            at=bytes([int(qv[i]) for i in range(n)]).hex()
            s+=f'''def localWholeZ{j} : WholeZRows :=
  ⟨{json.dumps(item['iF'])},
   {json.dumps(item['hBezout'])},
   {json.dumps(item['iQ'])}⟩

def localCubic{j} : CubicResidueWitness :=
  ⟨{json.dumps(at)}, {json.dumps(item['kInv'])}⟩

'''
        # Record exact index/weight ancestry. Each literal equality is
        # checked by the native wrapper itself, not the Python list index.
        s+=f'def wholeZW_{group} : List (Spectral101Entry × WholeZRows × CubicResidueWitness) := ['
        s+=', '.join(f'(spectral101Entry{j}, localWholeZ{j}, localCubic{j})' for j in indices)+']\n'
        emit['SDIRKSevenAALocalHornerData'+group+'.lean']=s+tail
    return emit

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('spectral',type=Path)
    p.add_argument('fixture',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    for name,t in emit(a.spectral,a.fixture).items():
        if a.write:(a.write/name).write_text(t)
        if a.verify:
            target=a.verify/name
            assert target.is_file() and target.read_text()==t, f'data mismatch: {target}'
    if a.verify: print('all 17 local witness rows match the frozen exact fixture')
