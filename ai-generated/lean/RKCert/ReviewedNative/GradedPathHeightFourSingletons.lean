module

public import RKCert.ReviewedNative.GradedPathHeightMarkedSupport

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Words
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [Field R]
variable {N : Matrix I I R} {b : I→R} (D : Profile N b 7) (clock : I→R)

/-- At a zero seven-hop sum, a one-mark calibration together with ten true
interior nonzero two-mark tests precludes four singleton interior levels.
There is no noncancellation premise for individual path products. -/
theorem no_four_singletons (alpha : ℕ→R) (tall : b ⬝ᵥ fw N 7 1=0)
    (cal : ∀ r≤6,∀ z,oneRead N clock b r z=0 → z=alpha r)
    (twice : ∀ r t,0<r → r<t → t<6 → twoRead N clock b r t (alpha r) (alpha t)≠0)
    {a k l d : ℕ} {ia ik il id : I} (pos : 0<a) (ak : a<k) (kl : k<l) (ld : l<d) (up : d≤6)
    (A : D.Alone a ia) (K : D.Alone k ik) (L : D.Alone l il) (Rr : D.Alone d id) : False := by
  have left : bw N (7-l) b il≠0 := by
    intro z
    have va := cal a (by omega) _ (zero_early_one D clock (by omega) (by omega) A L z)
    have vk := cal k (by omega) _ (zero_early_one D clock kl (by omega) K L z)
    have dead := zero_early_two D clock ak kl (by omega) A K L z
    rw [va,vk] at dead
    exact twice a k pos ak (by omega) dead
  have right : fw N k 1 ik≠0 := by
    intro z
    have vl := cal (l-1) (by omega) _ (zero_late_one D clock kl (by omega) K L z)
    have vd := cal (d-1) (by omega) _ (zero_late_one D clock (by omega) (by omega) K Rr z)
    have dead := zero_late_two D clock kl ld (by omega) K L Rr z
    rw [vl,vd] at dead
    exact twice (l-1) (d-1) (by omega) (by omega) (by omega) dead
  have zn : bw N (7-k) b ik=0 :=
    (mul_eq_zero.mp ((scalar_cut D (by omega) K).symm.trans tall)).resolve_right right
  have zp : fw N l 1 il=0 :=
    (mul_eq_zero.mp ((scalar_cut D (by omega) L).symm.trans tall)).resolve_left left
  have va := cal a (by omega) _ (zero_early_one D clock ak (by omega) A K zn)
  have vd := cal (d-1) (by omega) _ (zero_late_one D clock ld (by omega) L Rr zp)
  have dead := outer_zero D clock ak kl ld (by omega) A K L Rr right zp
  rw [va,vd] at dead
  exact twice a (d-1) pos (by omega) (by omega) dead

end RKResearch.Certified.GradedPathHeight.Words
