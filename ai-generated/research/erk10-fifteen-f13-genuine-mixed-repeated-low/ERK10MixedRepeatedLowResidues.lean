module

public import Init

/-! Exact repeated high-endpoint visible dual ranks and short terminal cuts. -/

@[expose] public section
namespace RKCert.ERK10MixedRepeatedLowResidues

set_option maxHeartbeats 0
set_option maxRecDepth 25000

structure Table where
  id : Nat
  rows : List (Int × Int × Int × Int)

def six : Table := ⟨0,[(1,3,4,11),(3,7,8,12),(4,8,3,2),(7,4,9,8),(10,8,3,5),(11,7,8,5)]⟩
def seven1 : Table := ⟨1,[(1,3,9,11),(2,0,9,5),(3,7,8,12),(4,8,8,2),(7,4,7,8),(10,8,2,5),(11,7,11,5)]⟩
def seven2 : Table := ⟨2,[(1,9,10,12),(2,8,3,9),(3,6,11,6),(6,10,11,7),(8,10,2,5),(11,6,2,9),(12,8,10,2)]⟩
def seven3 : Table := ⟨3,[(1,8,4,6),(2,6,10,11),(5,3,2,9),(8,4,4,9),(9,11,7,11),(10,12,7,11),(11,3,2,11)]⟩
def seven4 : Table := ⟨4,[(1,6,10,3),(3,3,11,8),(4,12,6,10),(5,11,6,11),(6,4,9,5),(9,3,11,12),(12,6,3,7)]⟩
def seven5 : Table := ⟨5,[(1,3,12,11),(3,7,9,12),(4,8,10,2),(5,0,8,10),(7,4,11,8),(10,8,11,5),(11,7,10,5)]⟩
def seven6 : Table := ⟨6,[(1,3,7,11),(3,7,6,12),(4,8,5,2),(6,0,1,1),(7,4,9,8),(10,8,4,5),(11,7,12,5)]⟩
def seven7 : Table := ⟨7,[(1,3,5,11),(3,7,1,12),(4,8,9,2),(7,4,4,8),(8,0,12,10),(10,8,8,5),(11,7,7,5)]⟩
def seven8 : Table := ⟨8,[(1,3,6,11),(3,7,3,12),(4,8,2,2),(7,4,2,8),(9,0,5,5),(10,8,3,5),(11,7,4,5)]⟩
def seven9 : Table := ⟨9,[(1,3,2,11),(3,7,2,12),(4,8,11,2),(7,4,6,8),(10,8,5,5),(11,7,5,5),(12,0,4,4)]⟩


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


theorem dual_six : valid six = true := by decide +kernel
theorem dual_seven1 : valid seven1 = true := by decide +kernel
theorem mark_seven1 : exceptions seven1 = [(10,0)] := by decide +kernel
theorem tail_seven1 : allowedTails seven1 = [] := by decide +kernel
theorem dual_seven2 : valid seven2 = true := by decide +kernel
theorem mark_seven2 : exceptions seven2 = [(10,0)] := by decide +kernel
theorem tail_seven2 : allowedTails seven2 = [] := by decide +kernel
theorem dual_seven3 : valid seven3 = true := by decide +kernel
theorem mark_seven3 : exceptions seven3 = [(10,0)] := by decide +kernel
theorem tail_seven3 : allowedTails seven3 = [(12,3,6,6)] := by decide +kernel
theorem dual_seven4 : valid seven4 = true := by decide +kernel
theorem mark_seven4 : exceptions seven4 = [(10,0)] := by decide +kernel
theorem tail_seven4 : allowedTails seven4 = [] := by decide +kernel
theorem dual_seven5 : valid seven5 = true := by decide +kernel
theorem mark_seven5 : exceptions seven5 = [(10,0)] := by decide +kernel
theorem tail_seven5 : allowedTails seven5 = [] := by decide +kernel
theorem dual_seven6 : valid seven6 = true := by decide +kernel
theorem mark_seven6 : exceptions seven6 = [(10,0)] := by decide +kernel
theorem tail_seven6 : allowedTails seven6 = [] := by decide +kernel
theorem dual_seven7 : valid seven7 = true := by decide +kernel
theorem mark_seven7 : exceptions seven7 = [(10,0)] := by decide +kernel
theorem tail_seven7 : allowedTails seven7 = [] := by decide +kernel
theorem dual_seven8 : valid seven8 = true := by decide +kernel
theorem mark_seven8 : exceptions seven8 = [(10,0)] := by decide +kernel
theorem tail_seven8 : allowedTails seven8 = [] := by decide +kernel
theorem dual_seven9 : valid seven9 = true := by decide +kernel
theorem mark_seven9 : exceptions seven9 = [(10,0)] := by decide +kernel
theorem tail_seven9 : allowedTails seven9 = [] := by decide +kernel
theorem pure_square_six : squareDifference six = 1 := by decide +kernel
theorem one_line_seven : [seven2,seven3,seven4].map squareDifference = [2,6,1] := by decide +kernel
end RKCert.ERK10MixedRepeatedLowResidues

#print axioms RKCert.ERK10MixedRepeatedLowResidues.six_no_differenced_terminal
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_six
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven1
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven1
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven1
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven2
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven2
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven2
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven3
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven3
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven3
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven4
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven4
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven4
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven5
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven5
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven5
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven6
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven6
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven6
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven7
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven7
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven7
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven8
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven8
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven8
#print axioms RKCert.ERK10MixedRepeatedLowResidues.dual_seven9
#print axioms RKCert.ERK10MixedRepeatedLowResidues.mark_seven9
#print axioms RKCert.ERK10MixedRepeatedLowResidues.tail_seven9
#print axioms RKCert.ERK10MixedRepeatedLowResidues.pure_square_six
#print axioms RKCert.ERK10MixedRepeatedLowResidues.one_line_seven
