module

public import RKCert.ReviewedNative.SDIRK8LostPair01
public import RKCert.ReviewedNative.SDIRK8LostPair02
public import RKCert.ReviewedNative.SDIRK8LostPair03
public import RKCert.ReviewedNative.SDIRK8LostPair12
public import RKCert.ReviewedNative.SDIRK8LostPair13
public import RKCert.ReviewedNative.SDIRK8LostPair23
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

def Obstructs (g : K) (t : Tall K) := t.e=0 ∧ sTest t=0 ∧ rTest g t=0

/-- At least three of the four distinct sites are legal, even if
another one holds two unrelated physical rows. The two homogeneous
coefficient tests never divide by a mark or unshifted reading. -/
theorem three_legal {g : K} (ng : g≠0) {c : Fin 4→K} {z : ℕ→K} {q : Fin 4}
    (lost : LegalZeros g z c q) : Obstructs g (origins g z) := by
  have base:=lost (fun _=>false) rfl
  change (origins g z).e=0 at base
  have both : g^2*rTest g (origins g z)=0 ∧ g^4*sTest (origins g z)=0:=by
    fin_cases q
    · exact recover_two (by norm_num) (by norm_num) (by norm_num)
        (control12 lost base (by decide) (by decide)) (control23 lost base (by decide) (by decide))
    · exact recover_two (by norm_num) (by norm_num) (by norm_num)
        (control02 lost base (by decide) (by decide)) (control23 lost base (by decide) (by decide))
    · exact recover_two (by norm_num) (by norm_num) (by norm_num)
        (control01 lost base (by decide) (by decide)) (control13 lost base (by decide) (by decide))
    · exact recover_two (by norm_num) (by norm_num) (by norm_num)
        (control01 lost base (by decide) (by decide)) (control12 lost base (by decide) (by decide))
  exact ⟨base,(mul_eq_zero.mp both.2).resolve_left (pow_ne_zero 4 ng),
    (mul_eq_zero.mp both.1).resolve_left (pow_ne_zero 2 ng)⟩

theorem choose_block (s : Fin 4→Fin 9) (inj : Function.Injective s) (m : Fin 9) :
    ∃q : Fin 4,∀j,j≠q → s j≠m := by
  by_cases hit : ∃q,s q=m
  · obtain ⟨q,z⟩:=hit
    exact ⟨q,fun j ne e=>ne (inj (e.trans z.symm))⟩
  · exact ⟨0,fun j _ e=>hit ⟨j,e⟩⟩

theorem left_inj : Function.Injective leftSite := by
  intro i j e
  apply Fin.ext
  have m:=congrArg Fin.val e
  change 4+i.val=4+j.val at m
  omega

theorem right_inj : Function.Injective rightSite := by
  intro i j e
  apply Fin.ext
  have m:=congrArg Fin.val e
  change 4-i.val=4-j.val at m
  have u:=i.isLt
  have v:=j.isLt
  omega

end RKResearch.Certified.Graded.DepthEight.LostHead
