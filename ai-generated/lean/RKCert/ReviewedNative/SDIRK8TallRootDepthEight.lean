module

public import Init

@[expose] public section

/-! Exact finite cut roles, layout census and real diagonal brackets for the exceptional
width-ten depth-eight theorem. The unrestricted-depth theorem has a separate native port. -/
namespace RKCert.Portable.SDIRK8TallRootDepthEight
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

def inside : List Nat := [1,2,3,4,5,6]
def cuts : List (Nat × Nat × Nat × Nat) := inside.flatMap fun a =>
  (inside.filter (fun b => a < b)).flatMap fun b =>
  (inside.filter (fun c => b < c)).flatMap fun c =>
  (inside.filter (fun d => c < d)).map fun d => (a,b,c,d)
def extra : List (List Nat) := [[]] ++ (List.range 8).map (fun i => [i]) ++
  (List.range 8).flatMap (fun i => ((List.range 8).filter (fun j => i ≤ j)).map fun j => [i,j])
def singles (ex : List Nat) : List (Nat × Nat × Nat × Nat) := cuts.filter fun (a,b,c,d) =>
  !(ex.contains a || ex.contains b || ex.contains c || ex.contains d)
def paid (r s : Nat) : Bool := decide (0<r ∧ r<s ∧ s<6 ∧ 0<r*(6-s))
def roles : Nat × Nat × Nat × Nat → Bool
  | (a,b,c,d) => paid a b && paid (c-1) (d-1) && paid a (d-1)
theorem allPhysicalCuts : cuts.length=15 ∧ cuts.all roles=true := by decide
theorem allOrderedWidths : extra.length=45 ∧ extra.all (fun e => !(singles e).isEmpty)=true := by decide
theorem allPlacements : (extra.flatMap singles).length = 225 ∧ (extra.flatMap singles).all roles = true := by decide

def homogeneousL (t : Int) : Int :=
  1000^7-56*t*1000^6+1176*t^2*1000^5-11760*t^3*1000^4+
  58800*t^4*1000^3-141120*t^5*1000^2+141120*t^6*1000-40320*t^7

def brackets : List Int := [47,70,106,169,298,639,2169]
theorem sevenStrictRealBrackets : brackets.all (fun q => decide (homogeneousL q * homogeneousL (q+1) < 0)) = true := by decide

end RKCert.Portable.SDIRK8TallRootDepthEight
