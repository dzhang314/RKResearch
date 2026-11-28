#!/usr/bin/env python3
from low_data import *
w=quads(6)[0];c,g,l,_=cofactor_line(w,6)
vals=[(0,c,tuple(w[x]for x in c),g,l)]
for i,w in enumerate(quads(7),1):
 c,g,l,_=cofactor_line(w,7)
 vals.append((i,c,tuple(w[x]for x in c),g,l))
print("""import Init

/-! Exact repeated high-endpoint visible dual ranks and short terminal cuts. -/
namespace RKCert.ERK10MixedRepeatedLowResidues

set_option maxHeartbeats 0
set_option maxRecDepth 25000

structure Table where
  id : Nat
  rows : List (Int × Int × Int × Int)
""")
def label(k):return "six" if k==0 else f"seven{k}"
for k,c,w,g,l in vals:
 print('def',label(k),': Table := ⟨'+str(k)+',['+
     ','.join('('+','.join(map(str,a))+')'for a in zip(c,w,g,l))+']⟩')
print("""

def inv (x : Int) : Int :=
  (#[0,1,7,9,10,8,11,2,5,3,4,6,12] : Array Int).getD ((x % 13).toNat) 0

def sum (q : Table) (f : Int → Int → Int → Int → Int) : Int :=
  (q.rows.foldl (fun a (x,w,g,l) => a+f x w g l) 0) % 13

def gauss : Nat → Nat → List (List Int) → Bool
  | 0, _, _ => true
  | n+1, j, rows =>
    match rows.find? (fun r => r.getD j 0 != 0) with
    | none => false
    | some r =>
      let s := inv (r.getD j 0)
      gauss n (j+1) ((rows.erase r).map fun t =>
          t.zipWith (fun a b => (a-b*(t.getD j 0)*s)%13) r)

def valid (q : Table) : Bool :=
  let r := q.rows.length-5
  let A := (List.range 5).map (fun k =>
    q.rows.map fun (x,w,_,_) => if x == 1 then 0 else (w*x^k)%13)
  let B := (List.range r).map (fun k => q.rows.map fun (x,_,g,_) => (g*x^k)%13)
  q.rows.all (fun (_,_,_,l) => l != 0) &&
  (List.range 5).all (fun k => sum q (fun x w _ l => if x == 1 then 0 else w*x^k*l) == 12) &&
  (List.range r).all (fun k => sum q (fun x _ g l => g*l*x^k)==0) &&
  gauss q.rows.length 0 (A++B)

def lastCofactor (q : Table) (wF : Int) : Int :=
  let (_,wE,_,lE) := q.rows.headD (0,0,0,0)
  ((1-(wE-wF)*lE)*inv wF)%13

def markedSquare (q : Table) (wF : Int) : Int :=
  let (_,wE,_,lE) := q.rows.headD (0,0,0,0)
  (sum q (fun x w _ l => if x == 1 then 0 else w*l*l*inv x) +
      wF*(lastCofactor q wF)^2 + (wE-wF)*lE^2) % 13

def exceptions (q : Table) : List (Nat × Int) :=
  (((List.range 12).map (·+1)).filter (fun w => markedSquare q (Int.ofNat w)==0)).map
   (fun w => (w,lastCofactor q (Int.ofNat w)))

def squareDifference (q : Table) : Int :=
  sum q (fun x w g _ => (x-1)*(x*g)^2*inv w)

def ordinary (q : Table) : List (Int × Int) :=
  ((q.rows.filter fun (x,w,_,_) => x != 1 && w != 0).map fun (x,w,g,_) => ((1-x)%13,(w*inv g)%13))

-- y=1 contributes the same actual hidden receiver at every power, so
-- a difference of positive moments eliminates it without assuming zero taps.
def differencedPairs : List (Int × Int) :=
  let A := fun y : Int => (y^3*inv 3-y^2*inv 2)%13
  let B := fun y : Int => (y^4*inv 4-y^3*inv 3)%13
  (ordinary six).flatMap fun (z,rz) =>
    ((ordinary six).filter fun (x,rx) =>
       x != z && (rx*(B x-z*A x)-rz*(B z-z*A z))%13 == 0).map fun (x,_) => (z,x)

theorem six_no_differenced_terminal : differencedPairs = [] := by decide +kernel

def allowedTails (q : Table) : List (Int × Int × Int × Int) :=
  let S := ordinary q
  S.flatMap fun (z,rz) =>
    (S.filter fun (x,_) => x != z).flatMap fun (x,rx) =>
      let f := fun (u w : Int) (k : Nat) =>
        ((w*u^(k+1)-rz*z^(k+1))*inv (Int.ofNat (k+1)))%13
      if f x rx 2 != (z*f x rx 1)%13 then [] else
        let L := ((z*f x rx 2-f x rx 3)*inv (x-z))%13
        (S.filter fun (t,rt) => t != x && t != z &&
           (f t rt 3+(t-z)*L-(z+x)*f t rt 2+z*x*f t rt 1)%13 == 0).map
            fun (t,_) => (z,x,t,L)

""")
checks=['six_no_differenced_terminal']
for k,*_ in vals:
 s=label(k)
 print(f'theorem dual_{s} : valid {s} = true := by decide +kernel')
 checks.append('dual_'+s)
 if k:
  print(f'theorem mark_{s} : exceptions {s} = [(10,0)] := by decide +kernel')
  print(f'theorem tail_{s} : allowedTails {s} = '+('[(12,3,6,6)]' if k==3 else '[]')+' := by decide +kernel')
  checks.extend(('mark_'+s,'tail_'+s))
print('theorem pure_square_six : squareDifference six = 1 := by decide +kernel')
print('theorem one_line_seven : [seven2,seven3,seven4].map squareDifference = [2,6,1] := by decide +kernel')
print('end RKCert.ERK10MixedRepeatedLowResidues\n')
for c in (*checks,'pure_square_six','one_line_seven'):
 print('#print axioms RKCert.ERK10MixedRepeatedLowResidues.'+c)
