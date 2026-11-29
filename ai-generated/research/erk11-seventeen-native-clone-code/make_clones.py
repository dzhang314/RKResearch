#!/usr/bin/env python3
"""Plan literal x/y interpolation, barycentric null and clone-row gates."""
from pathlib import Path
from contextlib import redirect_stdout
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"erk11-seventeen-native-physical-bound"))
with redirect_stdout(sys.stderr):
    from physical_gen import *
from finish import card,lift
from primitives import ev

Z,O=Q(0),Q(1)
fresh=[Q(1,2),M.vars[7]]
nodes=[S,S+[fresh[0]]]
hrows=[]
eta=[]
for k,ns in enumerate(nodes):
    delta=pre[k+1][2]
    hd=[-x for x in delta[:-1]]
    p,om=card(ns,Q)
    h=lift([oi*ev(f,fresh[k]) for oi,f in zip(om,p)],Q)
    assert [a.i for a in h]==[a.i for a in hd]
    q=pre[k][1][1][-1]/pre[k+1][1][0][-1]
    for j in range(k+14):
        z=sum((h[i]*A[i][j]for i in range(j+1,k+14)),Z)+q*pre[k][2][j]
        assert z.i==A[k+14][j].i
    hrows.append(h)
    eta.append(q)

def addr(q): return ix[q.i]

print("""import ClockMeshCode

namespace ERKPhysical.ClockMesh
open Cards
set_option maxRecDepth 200000
set_option maxHeartbeats 0
""")
for name,a in [("freshIds",fresh),("etaIds",eta)]:
    print(f"def {name} : Array Nat := "+M.arr(map(addr,a)))
for name,seq in [("oldNodeIds",nodes),("liftedHIds",hrows),("ThetaIds",[pp[2] for pp in pre])]:
    print(f"def {name} : Array (Array Nat) := "+M.arr(M.arr(map(addr,a))for a in seq))
print("""/-- Standard cardinal interpolation through the actual old scalar sites. -/
def ordinaryNodeCard (nodes : List Ref) (k : Nat) : List Ref :=
  poly arRef (leaveOut nodes k)
def omDen (nodes : List Ref) (k : Nat) : Ref :=
  arRef.inv (ev arRef nodes[k]! (ordinaryNodeCard nodes k))
def scalarInterpolate (r k : Nat) : Ref :=
  let nodes:=refs (oldNodeIds[r]!)
  arRef.mul (omDen nodes k)
    (ev arRef (some freshIds[r]!) (ordinaryNodeCard nodes k))
def physicalLift (f : Nat→Ref) (j : Nat) : Ref :=
  if j=0 then f 0 else if j<6 then some zeroAddr
  else if j=12 || j=13 then arRef.mul (arRef.lit 1 2) (f 7)
  else if j>=14 then f (j-6)
  else f (j-5)
def hCode (r j : Nat) : Ref := physicalLift (scalarInterpolate r) j

/-- The actual first barycentric null, including its two unit reads
on the physical repeated columns. The second null is e_x−h_x below. -/
def firstTheta (j : Nat) : Ref :=
  let nodes:=refs (oldNodeIds[0]!)
  if j=12 || j=13 then some oneAddr
  else if 0<j && j<6 then some zeroAddr
  else divR arRef (arRef.mul (arRef.lit 2 1)
      (omDen nodes (if j=0 then 0 else j-5))) (omDen nodes 7)
def cloneTap (r j : Nat) : Ref :=
  let taps:=(List.range (14+r-(j+1))).map fun k =>
    let i:=j+1+k
    arRef.mul (some (liftedHIds[r]!)[i]!) (some (idsA[i]!)[j]!)
  arRef.add (accum arRef (some zeroAddr) taps)
    (arRef.mul (some etaIds[r]!) (some (ThetaIds[r]!)[j]!))

theorem theta14Gate :
   (List.range 14).all (fun j=>decide (firstTheta j=some (ThetaIds[0]!)[j]!))=true :=
  by decide +kernel
theorem theta15Gate :
  (List.range 14).all (fun j=>decide (arRef.neg (some (liftedHIds[0]!)[j]!)=some (ThetaIds[1]!)[j]!))=true ∧
   (ThetaIds[1]!)[14]!=oneAddr := by decide +kernel
#print axioms theta14Gate
#print axioms theta15Gate
""".replace("[14]!=oneAddr","[14]! = oneAddr"))
for r in range(2):
    print(f"""theorem cloneTapGate{r} :
    (List.range {14+r}).all (fun j=>decide (cloneTap {r} j=some (idsA[{14+r}]!)[j]!))=true :=
  by decide +kernel
#print axioms cloneTapGate{r}
""")
for r in range(2):
    cells=tuple(range(14+r))
    for a in range(0,len(cells),4):
        n=min(4,len(cells)-a)
        print(f"""theorem liftGate{r}At{a} :
    (List.range {n}).all (fun j=>decide (hCode {r} ({a}+j)=some (liftedHIds[{r}]!)[{a}+j]!))=true :=
  by decide +kernel
#print axioms liftGate{r}At{a}
""")
print("end ERKPhysical.ClockMesh")

