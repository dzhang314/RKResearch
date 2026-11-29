#!/usr/bin/env python3
"""Split cardinal tape into reusable polynomial, moment and pool records."""
from contextlib import redirect_stdout
from pathlib import Path
from math import factorial
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"erk11-seventeen-native-physical-bound"))
with redirect_stdout(sys.stderr):
    from physical_gen import *
from finish import card
from primitives import ev,cardinal
def ida(q):return ix[q.i]
def a1(q):return M.arr(map(ida,q))
def a2(q):return M.arr(a1(r) for r in q)
def a3(q):return M.arr(a2(r) for r in q)
ns=[S,S+[Q(1,2)],S+[Q(1,2),M.vars[7]]]
allC=[];allD=[];allU=[]
for r,n in enumerate(ns):
    P,I=card(n,Q)
    allC.append(P)
    allD.append([ev(p,v)for p,v in zip(P,n)])
    allU.append([[w*cardinal(p,m,Q)for w,p in zip(I,P)]
        for m in range(1,6 if r==0 else 4)])
print("""import BetaTablesModel

namespace ERKPhysical.BetaTables
open Cards ClockMesh Donor
set_option maxRecDepth 130000
set_option maxHeartbeats 0
""")
for name, value in [('cardinalIDs',a3(allC)),('denominatorIDs',a2(allD)),('pooledIDs',a3(allU))]:
    print(f"def {name} := {value}")
print("""
def cRefs (r k : Nat) : List Ref := refs ((cardinalIDs[r]!)[k]!)
def dID (r k : Nat) : Nat := (denominatorIDs[r]!)[k]!
def wID (r m k : Nat) : Nat := ((pooledIDs[r]!)[m-1]!)[k]!

def rootedBetaPool (r m k : Nat) : Ref :=
  arRef.mul (arRef.inv (some (dID r k))) (integral arRef m (cRefs r k))
def stageReadShort (r m j : Nat) : Ref :=
  if j=0 then some (wID r m 0)
  else if j<6 then some zeroAddr
  else if j=12 || j=13 then
    if r=0 then earlyHalf m (some (wID r m 7)) (j=13)
    else lateHalf m (some (wID r m 7)) (j=13)
  else if j≥14 then some (wID r m (j-6))
  else some (wID r m (j-5))

theorem physicalArrangement :
    (List.range 3).all (fun r=>
      (List.range (if r=0 then 5 else 3)).all (fun a=>
        (List.range (14+r)).all (fun j=>
          decide (stageReadShort r (a+1) j=some (BIDs[r]![a]!)[j]!))))=true := by decide +kernel
#print axioms physicalArrangement

end ERKPhysical.BetaTables
""")
