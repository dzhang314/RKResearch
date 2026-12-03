"""Reconstruct phase witnesses over the full original polynomial quotients."""
from pathlib import Path
from functools import reduce
from math import lcm
import argparse,sys,runpy,json
from contextlib import redirect_stdout
from io import StringIO
from flint import fmpq_poly as Q
ap=argparse.ArgumentParser()
ap.add_argument('--repo',required=True,type=Path);ap.add_argument('--emit',type=Path)
a=ap.parse_args();r=a.repo.resolve()/'ai-generated/research'
sys.argv=['generate.py','--repo',str(a.repo)]
with redirect_stdout(StringIO()):
    M=runpy.run_path(str(r/'sdirk-eight-depth-seven-delayed-two-factors-native/generate.py'))['M']
co=json.loads((r/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
def ints(q):assert q.denom()==1;return '['+','.join(str(int(v)) for v in q)+']'
for n in [7,28]:
    p=Q(co['d'+str(n)]);red=lambda q:Q(q)%p
    A=[[red(v) for v in row]+[Q([int(i==j)]) for j in range(3)] for i,row in enumerate(M)]
    piv=[]
    for j in range(4):
        h=len(piv);k=next((k for k in range(h,3) if A[k][j]),None)
        if k is None:continue
        A[k],A[h]=A[h],A[k];d,t,_=A[h][j].xgcd(p);assert d==1
        A[h]=[red(t*v) for v in A[h]]
        for k in range(3):
            if k==h:continue
            s=A[k][j];A[k]=[red(v-s*w) for v,w in zip(A[k],A[h])]
        piv.append(j)
    assert piv==([0,1] if n==7 else [0,1,2])
    if n==7:
        jobs=[('product7',A[0],[1,0,-1]),('shift7',A[1],[0,1,-1])]
    else:
        jobs=[('clock28',A[1],[0,1,0]),('sum28',[red(v+w) for v,w in zip(A[1],A[2])],[0,1,1])]
    text='''module

public import RKCert.ReviewedNative.BilinearRowCombinations
public import RKCert.ReviewedNative.SDIRK8DelayedBilinears

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open SmallProjectiveCubicCut SmallProjectiveCubicCut.Combinations IntegerPolyRootReplay Bank
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

'''
    for name,row,shape in jobs:
        assert row[:3]==list(map(Q,[[i] for i in shape]))
        res=-row[3];den=int(res.denom());num=res*den
        coeff=[v*den for v in row[4:]]
        scale=lcm(*(int(v.denom()) for v in coeff));wt=[v*scale for v in coeff]
        real=[Q([den*i]) for i in shape]+[-num]
        for col in range(4):
            assert red(sum(w*Q(M[i][col]) for i,w in enumerate(wt))-scale*real[col])==0
        if name=='sum28':assert res==1
        text+=f'def {name}N : ZP:={ints(num)}\ndef {name}D : ℤ:={den}\n'
        x,y,z=wt
        text+=f'def {name}W : Witness:=⟨{ints(x)},{ints(y)},{ints(z)},{scale}⟩\n'
        cols=','.join('[]' if i==0 else (f'[{name}D]' if i==1 else f'[-{name}D]') for i in [shape[1],shape[2],shape[0]])
        text+=f'def {name}T : Bi ZP:=⟨IntegerPolyRootReplay.scale (-1) {name}N,{cols}⟩\n'
        text+='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 3000000 in\n'
        text+=f'theorem {name}Chk : checks {2**1536} 64 d{n} {name}W A0 R0 R1 {name}T=true := by decide\n\n'
        print('d%d'%n,name,'value degree',res.degree(),'literal denominator',den,'integer witness denominator bits',scale.bit_length())
    if n==7:
        shift=-A[1][3];product=-A[0][3]
        disc=red((1-shift)**2+4*product)
        assert disc.xgcd(p)[0]==1
        print('d7: exact rank two; discriminant unit in the full original quotient')
    else:assert red(A[1][3]*A[2][3]+A[0][3])==0
    text+='end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases\n'
    if a.emit:
        assert a.emit.is_dir();(a.emit/('SDIRK8DelayedPhaseData%d.lean'%n)).write_text(text)
