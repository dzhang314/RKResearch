module

public import Init

@[expose] public section
namespace RKResearch.ERK12R4GhostGuards

open Lean
variable {R : Type u} [Grind.CommRing R]

/-- A true paid row and its test by the cubic discrepancy force both
raw ghost taps zero when that discrepancy distinguishes the ghosts. -/
theorem rawPairSilent (x y v : R)
    (split : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (hv : v≠0) (hs : x+y=0) (ht : y*v=0) :
    x=0 ∧ y=0 := by
  have hy : y=0 := (split _ _ ht).resolve_right hv
  refine ⟨?_,hy⟩
  rw [hy] at hs
  grind only

/-- With a fitted nonzero spare head at the common clock, the true
uniform-mask comparison guards the possible affine-root switch. -/
theorem spareRootGuards (w r q F a : R)
    (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (hw : w≠0) (first : F=a) (later : F=a+w*q) (cubic : w*r=0) :
    r=0 ∧ q=0 := by
  have hq : w*q=0 := by grind only
  exact ⟨(split _ _ cubic).resolve_left hw,(split _ _ hq).resolve_left hw⟩

end RKResearch.ERK12R4GhostGuards

#print axioms RKResearch.ERK12R4GhostGuards.rawPairSilent
#print axioms RKResearch.ERK12R4GhostGuards.spareRootGuards

