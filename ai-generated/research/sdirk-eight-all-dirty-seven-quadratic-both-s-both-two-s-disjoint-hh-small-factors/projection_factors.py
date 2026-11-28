"""Exact folded resultants, identified factors, and genuine masks."""
from pathlib import Path
import sys
from time import monotonic
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-odd-pivot'))
from projection_folded import *
def bivar_factor():
    R,P,oldguards,scalar=build()
    t=monotonic()
    r=[R[0].resultant(q,'z') for q in R[1:]]
    assert [p.degrees() for p in r]==[(110,70,0),(114,77,0),(96,77,0),(92,70,0)]
    F,=[f for f,e in r[0].factor()[1] if e==2]
    assert F.degrees()==(7,6,0)
    G,=[f for f,e in r[3].factor()[1] if f.degrees()==(74,37,0)]
    Cs=[f for f,e in r[3].factor()[1] if f.degrees()[0]==0]
    assert [f.total_degree() for f in Cs]==[1,3,6]
    C=CZs.constant(1)
    for f in Cs:C*=f
    factorprod=[F**2,F**2,F**2*C*G,F**2*C*G]
    A=[]
    for P,Q in zip(r,factorprod,strict=True):
        hh,rr=divmod(P,Q);assert not rr
        A.append(hh.primitive()[1])
    assert [q.degrees() for q in A]==[(96,58,0),(100,65,0),(8,18,0),(4,11,0)]
    assert all(len(q.factor()[1])==1 and q.factor()[1][0][1]==1 for q in A)
    print('first folded projection decomposition checked',round(monotonic()-t,2),flush=True)
    # Every item of these groups is nonzero on the actual regular frame.
    allguards=[shape(g*swap(g)) for g in oldguards]
    U,V,r0,r1,r2=scalar[-5:]
    J=r1/(a-b)+r2
    allguards.extend([shape(ip(J.n)),shape(ip(((U-V)/(a-b)).n))])
    return R,A,F,G,C,Cs,allguards
