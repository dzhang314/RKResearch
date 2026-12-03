module

public import RKCert.ReviewedNative.SDIRK8BlindMaskSites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bilateral Phases CubicReads FrontRead
open RearRead TwoSiteSquare Square BlindMask
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

def kap (t : K) := 1+2*t-t^2
abbrev Y (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (b : Fin (s+1)→K) (g : K) (i : Fin (s+1)) :=
  signedY A b g i/g^2

theorem recenter_normalized (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (i : Fin (s+1)) :
    signedSecond A b i/g^2=kap (rear A g i)*b i+2*Y A b g i := by
  have d:=actual_first_signed o w lo g nz hd
  have e:=second_recenter A b g i d
  rw [←d] at e
  change signedSecond A b i=2*signedY A b g i+(g^2+2*g*(1-g-nodes A i)-(1-g-nodes A i)^2)*b i at e
  unfold kap rear Y
  field_simp [nz]
  linear_combination e

/-- Even at a zero output or repeated clock, the product of the
quartic mask and the signed two-step feed lives on just the two
original middle singletons. -/
theorem maskY_off (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) (i : Fin (s+1)) (a : i≠F.five) (d : i≠F.four) :
    U F i*Y A b g i=0 := by
  obtain ⟨hu,hv,h2,h3⟩:=front_mask_zero F nz (blind_head F o w lo nz hd short off)
  have W:=twin_graph_window o w lo nz hd F.sink F.at6 F.at5.2.1
  have zs:=source_Y_zero F o w lo nz hd short off
  have zt : signedY A b g F.t=0:=W.at0 _
  have zp : signedY A b g F.p=0:=by change reverseStep A g (reverseStep A g b) F.p=0;rw [W.left,W.at0,mul_zero]
  have zq : signedY A b g F.q=0:=by change reverseStep A g (reverseStep A g b) F.q=0;rw [W.right,W.at0,mul_zero]
  rcases frame_sites F (cover_full o w lo nz hd F.D i) with e|e|e|e|e|e|e|e|e|e
  · simp only [e,Y,zs.2,zero_div,mul_zero]
  · rw [e,hu,zero_mul]
  · rw [e,hv,zero_mul]
  · rw [e,h2,zero_mul]
  · rw [e,h3,zero_mul]
  · exact (d e).elim
  · exact (a e).elim
  · simp only [e,Y,zp,zero_div,mul_zero]
  · simp only [e,Y,zq,zero_div,mul_zero]
  · simp only [e,Y,zt,zero_div,mul_zero]

/-- The two individual contact masses are determined before any
ratio computation.  These are the original degree-six and degree-seven
reads, not products of components of a reflected tableau. -/
theorem two_mask_contacts (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) (k : ℕ) (hk : k≤1) :
    (∑ i,b i*U F i*kap (rear A g i)*rear A g i^k)+
      2*(U F F.five*Y A b g F.five*rear A g F.five^k+
        U F F.four*Y A b g F.four*rear A g F.four^k)=0 := by
  have nd : F.five≠F.four:=by
    intro e
    have f:=F.at5.2.1
    rw [e,F.at4.2.1] at f
    contradiction
  have tail:=sum_at_two (f:=fun i=>U F i*Y A b g i*rear A g i^k) nd
    (fun i a d=>by rw [maskY_off F o w lo nz hd short off i a d,zero_mul])
  rw [←tail,Finset.mul_sum,←Finset.sum_add_distrib]
  have d : ∑ i,signedSecond A b i*(U F i*rear A g i^k)=0:=by
    obtain ⟨d,e⟩:=signed_reads o g (head A g F.two) (head A g F.three)
    change (∑ i,signedSecond A b i*U F i)=0 at d
    change (∑ i,signedSecond A b i*(rear A g i*U F i))=0 at e
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · simpa only [pow_zero,mul_one] using d
    · simpa only [pow_one,mul_comm (U F _)] using e
  have left : (∑ i,(b i*U F i*kap (rear A g i)*rear A g i^k+2*(U F i*Y A b g i*rear A g i^k)))=
      (∑ i,signedSecond A b i*(U F i*rear A g i^k))/g^2:=by
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have eq:=recenter_normalized o w lo nz hd i
    rw [div_eq_mul_inv] at eq
    linear_combination -(U F i*rear A g i^k)*eq
  rw [left,d,zero_div]

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
