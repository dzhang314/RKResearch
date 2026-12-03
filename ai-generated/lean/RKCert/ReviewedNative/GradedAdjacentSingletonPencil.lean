module

public import RKCert.ReviewedNative.GradedPathHeightWindows
import Mathlib.Tactic.Ring

@[expose] public section

/-! A three-by-three pencil on two adjacent singleton levels. Only the
row must vanish off the active graph; the column may be nonzero there. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [CommRing R] {N : Matrix I I R} {b : I→R} {H : ℕ}
variable (D : Profile N b H)

theorem adjacent_dot {k : ℕ} {i j : I} (hi : D.Alone k i) (hj : D.Alone (k+1) j)
    {row col : I→R} (hr : D.Row (k+1) row) (hc : D.Col k col) :
    row ⬝ᵥ col=row i*col i+row j*col j := by
  classical
  have neq : i≠j:=by
    intro eq
    have bad : k=k+1:=hi.2.1.symm.trans ((congrArg D.level eq).trans hj.2.1)
    omega
  have restrict : (∑ l∈({i,j}:Finset I),row l*col l)=∑ l,row l*col l:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ miss
    by_contra hit
    obtain ⟨active,up⟩:=hr l (fun z=>hit (by rw [z,zero_mul]))
    have low:=hc l active (fun z=>hit (by rw [z,mul_zero]))
    by_cases atFirst : D.level l=k
    · exact miss (by simp [hi.2.2 l active atFirst])
    · exact miss (by simp [hj.2.2 l active (by omega)])
  change (∑ l,row l*col l)=_
  rw [←restrict]
  simp [neq]

def pencil3 (a : Fin 3→Fin 3→R) :=
  a 0 0*(a 1 1*a 2 2-a 1 2*a 2 1)-a 0 1*(a 1 0*a 2 2-a 1 2*a 2 0)+
    a 0 2*(a 1 0*a 2 1-a 1 1*a 2 0)

theorem adjacent_pencil {k : ℕ} {i j : I} (hi : D.Alone k i) (hj : D.Alone (k+1) j)
    (rows cols : Fin 3→I→R) (hr : ∀t,D.Row (k+1) (rows t)) (hc : ∀t,D.Col k (cols t)) :
    pencil3 (fun r c=>rows r ⬝ᵥ cols c)=0 := by
  have pair (r c : Fin 3) := D.adjacent_dot hi hj (hr r) (hc c)
  simp only [pencil3,pair]
  ring

end RKResearch.Certified.GradedPathHeight.Profile
