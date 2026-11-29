#!/usr/bin/env python3
"""Plan (but do not trust) the concrete high-clock operand registers."""
from pathlib import Path
from contextlib import redirect_stdout
import sys
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"erk11-seventeen-native-physical-bound"))
with redirect_stdout(sys.stderr):
    from physical_gen import *

Z,O=Q(0),Q(1)
w0=M.vars[4]
z0=Q(1,3)
scale=z0/w0
mix=-(w0*w0-Q(6)*w0+Q(4))/(w0*(w0-Q(2)))
from primitives import H as HEAD, coefficient, deriv, ev
raw=[[Z]+[coefficient(v,w0,Q) for v in row] for row in HEAD["B"]]
B=[r.copy() for r in raw]
B[5]=[a-mix*b for a,b in zip(B[5],raw[6])]
B[6]=[(O+mix)*v for v in raw[6]]
DB=[deriv(p,Q) for p in B]
x=S[2:]+[S[-1]]
assert len(x)==7
Rat=[v/scale for v in x]

def ixv(v):
    return ix[v.i]

# Check exact rational-expression graph identity before emitting an
# independent Lean arithmetic reference check for every low tap.
for i,r0 in enumerate(Rat):
    i0=i+7
    for j in range(7):
        other=sum((A[i0][7+k]*ev(DB[j],Rat[k]) for k in range(i)),Z)
        rhs=scale*ev(B[j],r0)-other
        assert rhs.i==A[i0][j].i,(i,j,rhs.i,A[i0][j].i)
rows=[f"def {name} : Nat := {address}" for name,address in
      [("zeroAddr",ixv(Z)),("oneAddr",ixv(O)),("oneThirdAddr",ixv(z0)),
       ("wAddr",ixv(w0)),("scaleAddr",ixv(scale)),("mixAddr",ixv(mix))]]
for name,rr in (("XIds",x),("ratioIds",Rat)):
    rows.append(f"def {name} : Array Nat := "+M.arr(map(ixv,rr)))
for name,table in (("rawBIds",raw),("mixBIds",B),("derivBIds",DB)):
    rows.append(f"def {name} : Array (Array Nat) := "+M.arr(M.arr(map(ixv,r)) for r in table))

def intList(cs):
    return "["+", ".join(M.it(int(k)) for k in cs)+"]"
for name,k in (("NumCs",0),("DenCs",1)):
    arr = M.arr(M.arr(intList(nd[k]) for nd in row) for row in HEAD["B"])
    rows.append(f"def {name} : Array (Array (List Int)) := {arr}")

print("""import CardCode

namespace ERKPhysical.ClockMesh
open Cards
set_option maxRecDepth 160000
set_option maxHeartbeats 0
""")
print("\n".join(rows))
print("""
def refs (cs : Array Nat) : List Ref := cs.toList.map some
def divR (o : Arithmetic α) (a b : α) := o.mul a (o.inv b)
def subR (o : Arithmetic α) (a b : α) := o.add a (o.neg b)
def mixScalar (o : Arithmetic α) (w : α) :=
  divR o (o.neg (o.add (subR o (o.mul w w) (o.mul (o.lit 6 1) w)) (o.lit 4 1)))
    (o.mul w (subR o w (o.lit 2 1)))
def integerRef (cs : List Int) : List Ref := cs.map (fun n => arRef.lit n 1)
def sourceCoefficient (i j : Nat) : Ref :=
  divR arRef
    (Cards.ev arRef (some wAddr) (integerRef ((NumCs[i]!)[j]!)))
    (Cards.ev arRef (some wAddr) (integerRef ((DenCs[i]!)[j]!)))

def mixedCoefficient (i j : Nat) : Ref :=
  if i=5 then subR arRef (some (rawBIds[5]!)[j]!)
    (arRef.mul (some mixAddr) (some (rawBIds[6]!)[j]!))
  else if i=6 then arRef.mul (arRef.add (some oneAddr) (some mixAddr)) (some (rawBIds[6]!)[j]!)
  else some (rawBIds[i]!)[j]!

def derivativeCoefficient (i j : Nat) : Ref :=
  arRef.mul (arRef.lit (j+1) 1) (some (mixBIds[i]!)[j+1]!)

def accum (o : Arithmetic α) (init : α) : List α → α
  | [] => init
  | x::xs => accum o (o.add init x) xs

def selectedLow (i j : Nat) : Ref :=
  let own := Cards.ev arRef (some ratioIds[i]!) (refs (mixBIds[j]!))
  let loans := (List.range i).map fun k =>
    arRef.mul (some (idsA[i+7]!)[k+7]!)
      (Cards.ev arRef (some ratioIds[k]!) (refs (derivBIds[j]!)))
  subR arRef (arRef.mul (some scaleAddr) own) (accum arRef (some zeroAddr) loans)

theorem scale_gate : divR arRef (some oneThirdAddr) (some wAddr)=some scaleAddr := by decide +kernel
theorem mix_gate : mixScalar arRef (some wAddr)=some mixAddr := by decide +kernel
theorem ratios_gate :
    (List.range 7).all (fun i => decide (divR arRef (some XIds[i]!) (some scaleAddr)=some ratioIds[i]!))=true :=
  by decide +kernel

theorem mixed_gate :
    (List.range 7).all (fun i=>(List.range 6).all
      (fun j=>decide (mixedCoefficient i j=some (mixBIds[i]!)[j]!)))=true :=
  by decide +kernel
theorem deriv_gate :
    (List.range 7).all (fun i=>(List.range 5).all
      (fun j=>decide (derivativeCoefficient i j=some (derivBIds[i]!)[j]!)))=true :=
  by decide +kernel
""")
for i in range(7):
    print(f"""theorem high_tap_{i+7} :
    (List.range 7).all (fun j=>decide (selectedLow {i} j = some (idsA[{i+7}]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_{i+7}
""")
for i in range(7):
    print(f"""theorem raw_gate_{i} :
    (List.range 5).all (fun j=>decide (sourceCoefficient {i} j = some (rawBIds[{i}]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_{i}
""")
print("end ERKPhysical.ClockMesh")

