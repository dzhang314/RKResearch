module

public import RKCert.ReviewedNative.SDIRK8SinglePaidOneOriginal
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoOriginal
public import RKCert.ReviewedNative.SDIRK8NineNotBothVertical

@[expose] public section

/-! A necessary condition on the actual finite-clock loci of a full
nine-edge chain. Each orientation starts from the corresponding end of
the original tableau. In particular no signed tableau is postulated. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight ShiftedWords ShiftedProbes Graded.VerticalSexticProjection
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem genuine_ratio {g r : K} (ng : g ≠ 0) (nr : r ≠ 0) (other : ¬ (r = g ∨ r = 2*g)) :
    r/g ≠ 0 ∧ r/g ≠ 1 ∧ r/g ≠ 2 := by
  refine ⟨div_ne_zero nr ng,?_,?_⟩
  · intro h
    exact other (Or.inl (by simpa only [one_mul] using (div_eq_iff ng).mp h))
  · intro h
    exact other (Or.inr ((div_eq_iff ng).mp h))

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

theorem actual_single_vertical_spectrum (o : HasOrder 8 A b) (w : s ≤ 10) (lo : A.IsLowerTriangular)
    (ng : g ≠ 0) (hd : ∀ i,A i i = g) (walk : ∃ j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.t = g → (∀ i,Bivariate.value g (F.u/g) (One.forms i) = 0) ∧ eval One.diagonal g = 0) ∧
      (F.u = g → (∀ i,Bivariate.value g (F.t/g) (One.forms i) = 0) ∧ eval One.diagonal g = 0) ∧
      (F.t = 2*g → (∀ i,Bivariate.value g (F.u/g) (Two.forms i) = 0) ∧ eval Two.diagonal g = 0) ∧
      (F.u = 2*g → (∀ i,Bivariate.value g (F.t/g) (Two.forms i) = 0) ∧ eval Two.diagonal g = 0) := by
  obtain ⟨F,endpoints,front,rear⟩ := actual_fourth_clock_eliminants o w lo ng hd walk
  obtain ⟨J,_,single⟩ := VerticalNodes.original_no_two_special o w lo ng hd walk
  have same (j : Fin 10) : J.spine.node j = F.spine.node j := Fin.ext ((J.index j).trans (F.index j).symm)
  have jt : J.t=F.t := by unfold Frame.t; rw [same]
  have ju : J.u=F.u := by unfold Frame.u; rw [same]
  rw [jt,ju] at single
  have lf (f : F.t=g ∨ F.t=2*g) :=
    genuine_ratio ng endpoints.live_rear (fun r => single ⟨f,r⟩)
  have lr (r : F.u=g ∨ F.u=2*g) :=
    genuine_ratio ng endpoints.live_front (fun f => single ⟨f,r⟩)
  refine ⟨F,endpoints,?_,?_,?_,?_⟩
  · intro f
    obtain ⟨v0,v1,v2⟩ := lf (Or.inl f)
    apply oneFront_at_original g _ ng v0 v1 v2
    have p := front (Or.inl f)
    rwa [f,← div_mul_cancel₀ F.u ng] at p
  · intro r
    obtain ⟨v0,v1,v2⟩ := lr (Or.inl r)
    apply oneRear_at_original g _ ng v0 v1 v2
    have p := rear (Or.inl r)
    rwa [r,← div_mul_cancel₀ F.t ng] at p
  · intro f
    obtain ⟨v0,v1,v2⟩ := lf (Or.inr f)
    apply twoFront_at_original g _ ng v0 v1 v2
    have p := front (Or.inr f)
    rwa [f,← div_mul_cancel₀ F.u ng] at p
  · intro r
    obtain ⟨v0,v1,v2⟩ := lr (Or.inr r)
    apply twoRear_at_original g _ ng v0 v1 v2
    have p := rear (Or.inr r)
    rwa [r,← div_mul_cancel₀ F.t ng] at p

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
