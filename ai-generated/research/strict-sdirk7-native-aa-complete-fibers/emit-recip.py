#!/usr/bin/env python3
from ast import literal_eval
from pathlib import Path
import sys,re
from flint import nmod_poly
from time import monotonic
src,dst=map(Path,sys.argv[1:])
s=src.read_text()
pat=r'def spectral101Entry(\d+) : Spectral101Entry :=\s+⟨(\d+),\s+(\[[\d, ]+\]),'
rows=re.findall(pat,s); assert len(rows)==17
t='''module
public import SDIRKSevenFastResidueProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour
'''
for js,ds,xs in rows:
    j=int(js); d=int(ds)
    if j<7:continue
    x=literal_eval(xs); assert len(x)==d
    p=[1]+[(-a)%101 for a in x[::-1]]
    b=[1]
    for m in range(1,d-1):
        b.append((-sum(p[i]*b[m-i] for i in range(1,m+1)))%101)
    assert (nmod_poly(p,101)*nmod_poly(b,101)).truncate(d-1)==nmod_poly([1],101)
    st=bytes(b).hex()
    t+=f'\ndef fastRecip{j} : List Nat := hexResidues {d-1} "{st}"\n'
t+='\nend RKResearch.Certified.MixedResidue.AAFour\nend\n'
dst.write_text(t)
