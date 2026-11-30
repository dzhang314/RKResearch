#!/usr/bin/env python3
"""Emit four explicit finite configurations and the general symmetric cubic tables."""
import argparse
import importlib.util
import json
from pathlib import Path


def load(path):
    spec=importlib.util.spec_from_file_location('aa_w_projection_data',path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def table(A):
    d={tuple(map(int,t)):int(c) for t,c in A.to_dict().items()}
    sr,wr,zr=map(int,A.degrees())
    assert wr==0
    return [[d.get((i,0,k),0) for k in range(zr+1)] for i in range(sr+1)]


def entries(research):
    parent=research/'strict-sdirk7-native-aa-ingress'
    p,q,_,_=load(parent/'generate-aa-w-projection.py').data(research)
    r=json.loads((parent/'AAFourSumsReceipt.json').read_text(encoding='utf-8'))
    assert r['prime']==13
    assert [x['sum'] for x in r['fibers']]==[0,1,3,4]
    return list(map(table,p)),list(map(table,q)),r['fibers']


def render(p,q,rows):
    def cs(ds):
        return '\n'.join(f'  | {i if i<3 else "_"} => {d}' for i,d in enumerate(ds))
    def entry(row):
        s,n,k=row['sum'],row['degree'],row['stripped_z_power']
        coeff=row['horizon_coefficients']
        assert len(coeff)==n+1
        return f'''  ⟨{s}, {n}, {k}, {coeff[-1]},
   {coeff[:-1]},
   {row['minor']}, {row['minor_inverse']},
   {row['raw_norm']}, {row['raw_norm_inverse']}⟩'''
    recs='\n'.join(f'def fourEntry{i} : FourData :=\n{entry(row)}\n' for i,row in enumerate(rows))
    return f'''module

public import SDIRKSevenResidueCompute

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

structure FourData where
  tag : Int
  degree : Nat
  strip : Nat
  lead : Int
  low : List Int
  minorVec : Vec
  minorInv : Vec
  normVec : Vec
  normInv : Vec

{recs}
def fourData (i : Fin 4) : FourData :=
  match i.val with
  | 0 => fourEntry0
  | 1 => fourEntry1
  | 2 => fourEntry2
  | _ => fourEntry3

def qCoeffs (i : Fin 4) : List (List Int) :=
  match i.val with
{cs(p)}

def bareCoeffs (i : Fin 4) : List (List Int) :=
  match i.val with
{cs(q)}

/-- Negative coefficient list for X^n minus the monic lower part. -/
def scaledLow (L : Int) : List Int → List Int
  | [] => []
  | c::cs => (-c*L^cs.length)::scaledLow L cs

def fourCfg (i : Fin 4) : Config :=
  let e := fourData i
  {{ prime := 13,
     lowWidth := e.degree-1,
     rel := (scaledLow e.lead e.low).map (fromInt 13),
     inverses := [
       (pad e.degree [fromInt 13 e.lead],
        pad e.degree [((fromInt 13 e.lead)^11)%13]),
       (e.minorVec,e.minorInv), (e.normVec,e.normInv)] }}

end RKResearch.Certified.MixedResidue.AAFour
end
'''


def main():
    p=argparse.ArgumentParser()
    p.add_argument('research',type=Path)
    p.add_argument('--write',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    data=render(*entries(a.research.resolve()))
    if a.write:a.write.write_text(data,encoding='utf-8')
    if a.verify:assert a.verify.read_text(encoding='utf-8')==data


if __name__=='__main__':
    main()
