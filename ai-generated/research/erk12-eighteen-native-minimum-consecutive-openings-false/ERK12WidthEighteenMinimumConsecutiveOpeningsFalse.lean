module
public import ERK12WidthEighteenMinimumLiteralResidualShift
public import ERK12WidthEighteenMinimumLiteralEventGeometry
public import ERK12NativeCommonConsecutivePaidOpeningsExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- Two consecutive actual common openings at the central cuts
cannot carry the same literal residual hull. This converts both
strict original primitives to the fixed two-payout inverse gate. -/
theorem actual_minimum_consecutive_openings_false (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) (C : MinimumLiteralCentralCuts M P.shared)
    {α γ : ℝ} (different : α≠γ) :
    let O := minimumLiteralOpeningLabels M P.shared
    let B := minimumLiteralResidualLabels M P.shared
    P.shared \ O C.i.val={α,γ} → P.shared \ O C.j.val={γ} → P.shared \ O C.p.val=∅ →
    B C.o.val=B C.i.val → B C.p.val=B C.j.val → False := by
  dsimp only
  let J := P.shared
  let O := minimumLiteralOpeningLabels M J
  let B := minimumLiteralResidualLabels M J
  intro before middle after firstStay secondStay
  change J \ O C.i.val={α,γ} at before
  change J \ O C.j.val={γ} at middle
  change J \ O C.p.val=∅ at after
  change B C.o.val=B C.i.val at firstStay
  change B C.p.val=B C.j.val at secondStay
  have αFree : α∈J \ O C.i.val := by rw [before]; exact Finset.mem_insert_self _ _
  have γFree : γ∈J \ O C.j.val := by rw [middle]; exact Finset.mem_singleton_self _
  have αM := P.sharedSubset (Finset.mem_sdiff.mp αFree).1
  have γM := P.sharedSubset (Finset.mem_sdiff.mp γFree).1
  have full := actual_minimum_free_residual_weight_full P strict prot Head marker gU rel flags ⟨γ,γFree⟩
  have oi : C.o.val≤12 := (show C.o.val ≤ C.j.val from C.oj).trans
    ((show C.j.val ≤ C.p.val from C.jp).trans C.p12)
  have ii : C.i.val≤12 := (show C.i.val ≤ C.o.val from C.io).trans oi
  have ji : C.j.val≤12 := (show C.j.val ≤ C.p.val from C.jp).trans C.p12
  have sameMid : B C.o.val=B C.j.val := C.plateauB
  have sameO : O C.o.val=O C.j.val := C.plateauO
  have oldFree : J \ O C.o.val={γ} := by rw [sameO,middle]
  have size := Finset.card_sdiff_of_subset (minimum_literal_opening_subset M J C.j.val)
  have le := Finset.card_le_card (minimum_literal_opening_subset M J C.j.val)
  rw [middle,Finset.card_singleton] at size
  change 1=J.card-(O C.j.val).card at size
  change (O C.j.val).card ≤ J.card at le
  have jTotal : J.card=(O C.j.val).card+1 := by omega
  have total := C.middleCount
  change (O C.j.val).card+(B C.j.val).card=5 at total
  have jd : (B C.j.val).card+0+J.card=6 := by omega
  have id : (B C.i.val).card+0+J.card=6 := by rw [←firstStay,sameMid]; exact jd
  have od : (B C.o.val).card+1+J.card=7 := by rw [sameMid]; omega
  have pd : (B C.p.val).card+1+J.card=7 := by rw [secondStay]; omega
  let Z := minimumResidualWeight P C.j.val
  have zw₁ : minimumResidualWeight P C.i.val=Z := by
    funext x
    change minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.i.val)).eval x=
      minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.j.val)).eval x
    rw [←firstStay,sameMid]
  have zw₂ : minimumResidualWeight P C.o.val=Z := by
    funext x
    change minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.o.val)).eval x=
      minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.j.val)).eval x
    rw [sameMid]
  have zw₃ : minimumResidualWeight P C.p.val=Z := by
    funext x
    change minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.p.val)).eval x=
      minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.j.val)).eval x
    rw [secondStay]
  apply fixed_two_consecutive_paid_openings_false P.grid P.five
    (fun x xm=>(P.roots x).mp xm) (fun x xm=>ne_of_gt (P.interior x xm).1)
    γM αM different Z full
  · intro f p fd f0 Pdeg observed
    have inFits (x : ℝ) (xm : x∈P.grid) (own : x∉J \ O C.i.val) :
        f.eval x=minimumResidualWeight P C.i.val x*p.eval x := by
      rw [before] at own
      rw [zw₁]
      refine observed x xm (fun e=>own (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (fun e=>own (by rw [e]; exact Finset.mem_insert_self _ _))
    obtain ⟨R,Rd,read⟩ := actual_minimum_normalized_scalar_transition P strict last prot Head w4 flags
      zeroLoud qDegree ii oi C.firstStep.le id od f p fd f0 Pdeg inFits
    refine ⟨R,Rd,fun x xm no=>?_⟩
    rw [←zw₂]
    exact read x xm (by
      change x∉J \ O C.o.val
      rw [oldFree,Finset.mem_singleton]
      exact no)
  · intro f p fd f0 Pdeg observed
    have inFits (x : ℝ) (xm : x∈P.grid) (own : x∉J \ O C.j.val) :
        f.eval x=minimumResidualWeight P C.j.val x*p.eval x := by
      rw [middle,Finset.mem_singleton] at own
      exact observed x xm own
    obtain ⟨R,Rd,read⟩ := actual_minimum_normalized_scalar_transition P strict last prot Head w4 flags
      zeroLoud qDegree ji C.p12 C.secondStep.le jd pd f p fd f0 Pdeg inFits
    refine ⟨R,Rd,fun x xm=>?_⟩
    rw [←zw₃]
    exact read x xm (by
      change x∉J \ O C.p.val
      rw [after]
      exact Finset.notMem_empty _)

#print axioms actual_minimum_consecutive_openings_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
