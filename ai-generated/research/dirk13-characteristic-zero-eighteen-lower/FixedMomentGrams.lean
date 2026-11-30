module

public import Init

@[expose] public section

namespace RKCert.DIRK13FixedMomentGrams
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

/-- A common exact denominator for every entry below. -/
def scale : Nat := 360360
def den (a k : Nat) (right : Bool) : Nat :=
  if right then (a+k+1)*(a+k+2) else a+k+1
def gram (a n : Nat) (right : Bool) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => Int.ofNat (scale/den a (i+j) right)))
def clears (a n : Nat) (right : Bool) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => scale%den a (i+j) right == 0))

/-- Fraction-free leading-pivot Bareiss. The zero guard can never certify a
nonzero result. All inputs below are square and every clearing divide is exact. -/
def ff : Nat → Int → List (List Int) → Int
  | 0, _, _ => 1
  | _+1, _, [] => 0
  | _+1, _, []::_ => 0
  | 1, _, (p::_)::_ => p
  | n+2, last, (p::r)::rs =>
    if p=0 then 0 else
    ff (n+1) p (rs.map (fun rr => List.zipWith (fun x y =>
      (p*x-(rr.headD 0)*y)/last) rr.tail r))

def cert (a : Nat) (right : Bool) (n recip : Nat) : Prop :=
  clears a n right = true ∧
  ff n 1 (gram a n right) * Int.ofNat recip = Int.ofNat (scale^n)

theorem ordinary7 : cert 0 false 7 2067909047925770649600000 := by unfold cert; decide
theorem ordinary6 : cert 0 false 6 186313420339200000 := by unfold cert; decide
theorem x6 : cert 1 false 6 172153600393420800000 := by unfold cert; decide
theorem xRight6 : cert 1 true 6 295415578275110092800000 := by unfold cert; decide
theorem xRight2 : cert 1 true 2 720 := by unfold cert; decide
theorem right3 : cert 0 true 3 43200 := by unfold cert; decide
theorem x4 : cert 1 false 4 423360000 := by unfold cert; decide

#print axioms ordinary7
#print axioms xRight6
#print axioms xRight2
#print axioms right3
end RKCert.DIRK13FixedMomentGrams
