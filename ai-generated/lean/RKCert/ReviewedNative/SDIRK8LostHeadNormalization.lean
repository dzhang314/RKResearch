module

public import RKCert.ReviewedNative.SDIRK8LostHead1
public import RKCert.ReviewedNative.SDIRK8LostHead2
public import RKCert.ReviewedNative.SDIRK8LostHead3
public import RKCert.ReviewedNative.SDIRK8LostHead4
public import RKCert.ReviewedNative.SDIRK8LostHead5
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
variable {K : Type*} [Field K] [CharZero K]

def exactTall (g x : K) : Tall K := ⟨W1 g x,W2 g x,W3 g x,W4 g x,W5 g x⟩
def dilate (k : K) (t : Tall K) : Tall K := ⟨k*t.a,k*t.b,k*t.c,k*t.d,k*t.e⟩

omit [CharZero K] in
theorem s_dilate (k : K) (t : Tall K) : sTest (dilate k t)=k^3*sTest t := by
  dsimp only [dilate,sTest]
  ring

omit [CharZero K] in
theorem r_dilate (g k : K) (t : Tall K) : rTest g (dilate k t)=k^3*rTest g t := by
  dsimp only [dilate,rTest]
  ring

theorem normalization (g x : K) :
    dilate 80640 (origins g (seed g (g*x) []))=dilate (g^3) (exactTall g x) := by
  unfold dilate exactTall
  rw [tall1,tall2,tall3,tall4,tall5]

omit [CharZero K] in
theorem rescale {g k : K} (nk : k≠0) (t : Tall K) : Obstructs g (dilate k t) ↔ Obstructs g t := by
  change k*t.e=0 ∧ sTest (dilate k t)=0 ∧ rTest g (dilate k t)=0 ↔ _
  rw [s_dilate,r_dilate]
  simp only [Obstructs,mul_eq_zero,nk,pow_ne_zero 3 nk,false_or]

theorem exact_tests (g t : K) (ng : g≠0) (lost : obstruction g t) : Obstructs g (exactTall g (t/g)) := by
  have a:=normalization g (t/g)
  rw [mul_div_cancel₀ _ ng] at a
  have h:=(rescale (g:=g) (k:=(80640:K)) (by norm_num) _).2 lost
  rw [a] at h
  exact (rescale (pow_ne_zero 3 ng) _).1 h

end RKResearch.Certified.Graded.DepthEight.LostHead
