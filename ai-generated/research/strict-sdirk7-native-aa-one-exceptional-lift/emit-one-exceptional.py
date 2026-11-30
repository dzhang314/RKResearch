#!/usr/bin/env python3
from argparse import ArgumentParser
import json
from pathlib import Path

def emit(j):
    d=json.loads(j.read_text()); assert len(d)==2
    L=['module','public import SDIRKSevenAAOneExceptionalTapeProgram','','@[expose] public section',
       'namespace RKResearch.Certified.MixedResidue.AAFour','']
    E=lambda x:json.dumps(x,separators=(', ',': '))
    for item,i in zip(d,(1,2)):
        t,u=item['exact'],item['residue']
        assert t['a']==u['a']==i
        assert all(t[k]>0 for k in ['dScale','qScale','detScale'])
        n=len(t['f'])-1
        assert n==(63 if i==1 else 51)
        tri=lambda k:[u[k+str(j)] for j in range(4)]
        L += [f'def exceptionExact{i} : ExcExact where',
              f'  tag:={i}',f'  qScale:={t["qScale"]}',f'  zPower:={t["qZPower"]}',
              f'  dScale:={t["dScale"]}',f'  detScale:={t["detScale"]}',
              f'  leadPower:={t["detLeadPower"]}',f'  steps:={len(t["d"])-4}',
              *(f'  {k}:={E(t[k])}' for k in ('dMask','detMask','q','d','r','f')),'',
              f'def exceptionRows{i} : ExcModRows where',
              f'  fInv:={u["fInv"]}',f'  qInv:={E(u["lead"])}',
              f'  dF:={E(tri("dcF"))}',f'  nF:={E(tri("pcF"))}',
              f'  dR:={E(tri("dcR"))}',f'  nR:={E(tri("pcR"))}','']
    L+=['def exceptionExact (two : Bool) : ExcExact := if two then exceptionExact2 else exceptionExact1',
        'def exceptionRows (two : Bool) : ExcModRows := if two then exceptionRows2 else exceptionRows1',
        'def exceptionVDim (two : Bool) : Nat := if two then 50 else 62','',
        'end RKResearch.Certified.MixedResidue.AAFour','end','']
    return '\n'.join(L)

if __name__=='__main__':
    a=ArgumentParser();a.add_argument('json',type=Path);a.add_argument('lean',type=Path)
    a.add_argument('--verify',action='store_true')
    q=a.parse_args(); l=emit(q.json)
    if q.verify:assert q.lean.read_text()==l
    else:q.lean.write_text(l)
