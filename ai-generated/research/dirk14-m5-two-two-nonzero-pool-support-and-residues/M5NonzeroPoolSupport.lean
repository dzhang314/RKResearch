module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5NonzeroPoolSupport

open Lean.Grind

variable {R : Type} [CommRing R]

theorem combinedCauchyCleared (G S Q V B L γ : R)
    (first : G*Q+S*V=0) (second : G*(B-L)+γ*S*Q=0) :
    G*G*(B-L)=γ*S*S*V := by
  have h₁ := congrArg (fun x : R => γ*S*x) first
  have h₂ := congrArg (fun x : R => G*x) second
  grind only

theorem countWithTwoEndpoints (w a : Nat) (h : 17=2+w+a) (e : 2≤a) :
    w≤13 := by
  omega

theorem commonRootNecessary (w v d : Nat) (a : w≤13) (b : v≤w)
    (c : 14-d≤v) (g : d≤3) : 1≤d ∧ 11≤v ∧ 11≤w := by
  omega

theorem countMissingAtFixedRoots (d w a r : Nat)
    (hd : d≤3) (hW : 14-d≤w) (hA : 17=2+w+a)
    (hR : r+1≤a) : r≤d ∧ 7-2*d≤7-d-r := by
  omega

end RKResearch.DIRK14.M5NonzeroPoolSupport

#print axioms RKResearch.DIRK14.M5NonzeroPoolSupport.combinedCauchyCleared
#print axioms RKResearch.DIRK14.M5NonzeroPoolSupport.countMissingAtFixedRoots
