module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.HighQuadraticCap

open Lean.Grind
variable {K : Type} [CommRing K]

theorem twoAmplitudeEliminant (a b u v : K) :
    u*(a*u+b*v)-(a*u^2+b*v^2) = b*v*(u-v) := by
  grind only

theorem gradeBudget :
  2*(2+4)=(12:Nat) ∧ 2*2+2+4=(10:Nat) ∧
  2*(1+5)=(12:Nat) ∧ 2*1+1+2+5=(10:Nat) := by decide

def physicalRoles : List (Nat × Nat × Nat × Nat) :=
  (List.range 20).flatMap fun n =>
    (List.range 20).flatMap fun r =>
      [2,3].flatMap fun g =>
        ((List.range 4).filter (fun k => 16 ≤ r && r ≤ n && n+g+k ≤ 19)).map
          (fun k => (n,r,g,k))

theorem highRoleBudget :
    physicalRoles.all (fun (n,r,g,k) => n ≤ 17 && n-r ≤ 1 && 2 ≤ g && k ≤ 1) =
      true := by decide

end RKResearch.DIRK14.HighQuadraticCap

#print axioms RKResearch.DIRK14.HighQuadraticCap.twoAmplitudeEliminant
#print axioms RKResearch.DIRK14.HighQuadraticCap.highRoleBudget
