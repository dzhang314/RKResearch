module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.NonfullQuadratic

open Lean.Grind
variable {K : Type} [CommRing K]

theorem lastCancellation (b a y t : K)
    (first : b*(a-y)=0) (w : t*b=1) :
    a=y ∧ b*y*a-b*y^2 = 0 := by
  have h := congrArg (fun z : K => t*z) first
  constructor <;> grind only

theorem sixFlags (e₆ e₇ e₈ e₉ e₁₀ e₁₁ : Nat)
    (six : e₆=13) (a : e₆<e₇) (b : e₇<e₈) (c : e₈<e₉)
    (d : e₉<e₁₀) (e : e₁₀<e₁₁) (nonfull : e₁₁≤18) :
    19-e₁₁=1 ∧ 19-e₁₀=2 ∧ 19-e₉=3 ∧
    19-e₈=4 ∧ 19-e₇=5 ∧ 19-e₆=6 := by omega

end RKResearch.DIRK14.NonfullQuadratic

#print axioms RKResearch.DIRK14.NonfullQuadratic.lastCancellation
#print axioms RKResearch.DIRK14.NonfullQuadratic.sixFlags
