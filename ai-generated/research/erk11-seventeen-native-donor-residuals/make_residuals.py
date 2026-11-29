#!/usr/bin/env python3
"""Recover the six actual suffix residual formulas, never refit."""
from pathlib import Path
from contextlib import redirect_stdout
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"erk11-seventeen-native-physical-bound"))
with redirect_stdout(sys.stderr):
    from physical_gen import *

Z=Q(0)
selected=[(12,1),(12,2),(11,2),(10,3),(10,4),(9,4)]
lam = [Z]*14
phys = [0,6,7,8,9,10,11,12,13]
sp = dict(zip(phys,S+[S[-1]]))
u = S[-1]
for j in phys:
    lam[j]=th[j]*(sp[j]-u)

def lhs(i,j):
    actual=[B14[0],B14[1],B14[2],th,B14[3]][i]
    return sum((actual[k]*A[k][j]for k in range(j+1,14)),Z)

def rhs(i,j):
    beta,gamma,L,mu=cs
    if i<3:return B14[i+1][j]-B14[i+1][-1]*th[j]
    if i==3:return beta*lam[j]+gamma*sg[j]
    return B14[4][j]-B14[4][-1]*th[j]+L*lam[j]+mu*sg[j]

for k,(j,i) in enumerate(selected,1):
    assert ix[(lhs(i,j)-rhs(i,j)).i]==ix[eps[k].i]==M.out[k]

def addr(q):return ix[q.i]
print("""import ClockMeshCode
namespace ERKPhysical.Donor
open Cards ClockMesh
set_option maxRecDepth 190000
set_option maxHeartbeats 0
""")
for name,row in [('thetaIds',th),('sigmaIds',sg),('schurIds',cs)]:
    print(f'def {name} : Array Nat := {M.arr(map(addr,row))}')
print(f"def donorNode : Array Nat := {M.arr(addr(sp.get(j,Z))for j in range(14))}")
print("def shiftIds : Array (Array Nat) := "+M.arr(M.arr(map(addr,r))for r in B14))
print("def choice : Array (Nat × Nat) := #["+', '.join(f'({j},{i})'for j,i in selected)+']')
print("""def qRef (i j : Nat) : Ref := some (shiftIds[i]!)[j]!
def thRef (j : Nat) : Ref := some thetaIds[j]!
def sgRef (j : Nat) : Ref := some sigmaIds[j]!
def lamRef (j : Nat) : Ref := arRef.mul (thRef j) (subR arRef (some donorNode[j]!) (some 3))
def adjRef (i j : Nat) : Ref := if i<3 then qRef i j else if i=3 then thRef j else qRef 3 j
def cbRef (i : Nat) : Ref := some schurIds[i]!
def rhsRef (i j : Nat) : Ref :=
  if i<3 then subR arRef (qRef (i+1) j) (arRef.mul (qRef (i+1) 13) (thRef j))
  else if i=3 then arRef.add (arRef.mul (cbRef 0) (lamRef j)) (arRef.mul (cbRef 1) (sgRef j))
  else arRef.add (arRef.add
    (subR arRef (qRef 4 j) (arRef.mul (qRef 4 13) (thRef j))) (arRef.mul (cbRef 2) (lamRef j)))
    (arRef.mul (cbRef 3) (sgRef j))

def lhsRef (i j : Nat) : Ref :=
  accum arRef (some zeroAddr) ((List.range (14-(j+1))).map fun d =>
    let k := j+1+d
    arRef.mul (adjRef i k) (some (idsA[k]!)[j]!))

def residualRef (i j : Nat) : Ref := subR arRef (lhsRef i j) (rhsRef i j)

""")
for k,(j,i) in enumerate(selected,1):
    print(f"theorem zeroOutput{k} : residualRef {i} {j}=some {M.out[k]} := by decide +kernel")
    print(f"#print axioms zeroOutput{k}")
print("end ERKPhysical.Donor")
