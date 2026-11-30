module

public import Init

@[expose] public section
namespace RKResearch.ERK12GhostSquarePole

open Lean

/-- The two original low primitive reads at physical row four, after
the literal kernel tap constraint has been used. -/
theorem calibratedTap {R : Type u} [Grind.CommRing R] (q s t a : R)
    (h₂ : 2*a*s=q^2) (h₃ : 3*a*t=q^3) :
    q^2*(2*q*s-3*t)=0 := by
  calc
    _ = 2*q^3*s-3*q^2*t := by grind only
    _ = 0 := by rw [← h₂,← h₃]; grind only

/-- At a uniform nonfitting common-root head, the canceled moment
identity kills its first pooled score without dividing by a residue. -/
theorem uniformBadPool {R : Type u} [Grind.CommRing R] (r s a m : R)
    (split : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (bad : r*a ≠ s) (moment : r*(a*m)=s*m) : m=0 := by
  have h : (r*a-s)*m=0 := by
    calc
      _ = r*(a*m)-s*m := by grind only
      _ = 0 := by rw [moment]; grind only
  exact (split _ _ h).resolve_left (by grind only)

theorem saturatedOrigin (s n flag : Nat)
    (lower : 13≤n+s) (upper : n+s+2≤14+flag) (hf : flag≤1) :
    flag=1 ∧ n+s=13 := by omega

end RKResearch.ERK12GhostSquarePole

#print axioms RKResearch.ERK12GhostSquarePole.calibratedTap
#print axioms RKResearch.ERK12GhostSquarePole.uniformBadPool
#print axioms RKResearch.ERK12GhostSquarePole.saturatedOrigin

