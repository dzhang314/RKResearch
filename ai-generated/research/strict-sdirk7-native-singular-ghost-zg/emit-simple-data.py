#!/usr/bin/env python3
from argparse import ArgumentParser
from pathlib import Path
import json


def emit(path):
    data=json.loads(path.read_text())
    assert [d['key'] for d in data]==['ZZ','ZG','AZ','AG']
    s=['module','public import SDIRKSevenSimpleGhostProgram','',
       '@[expose] public section','namespace RKResearch.Certified.MixedResidue.AAFour','']
    for d in data:
        s += [f"def simpleGhostExact{d['key']} : VisibleGhostExact where"]
        s += [f'  {k}:={json.dumps(d[k])}' for k in ('norm','qWeight','pWeight')]
        s += ['']
    s+=['end RKResearch.Certified.MixedResidue.AAFour','end','']
    return '\n'.join(s)


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('data',type=Path);p.add_argument('lean',type=Path)
    p.add_argument('--verify',action='store_true');a=p.parse_args()
    text=emit(a.data)
    if a.verify:assert a.lean.read_text()==text
    else:a.lean.write_text(text)
