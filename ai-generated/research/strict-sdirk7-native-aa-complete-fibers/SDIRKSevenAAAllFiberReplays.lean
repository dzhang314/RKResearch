module
public import SDIRKSevenAAFullLocalData
public import SDIRKSevenAAExactLocalJoin

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section

/-- Only literal modular Booleans, separated by independent finite
groups and never assumed true in the structural endpoint. -/
structure AAWholeFiberReplays : Prop where
  wholeSmall : (wholeZW_Small.all fun t=>wholeZPassed t.1 t.2.1)=true
  wholeMed : (wholeMedCheckedRows.all fun t=>wholeZFastTest t.1.1 t.2 t.1.2.1)=true
  whole14 : wholeZFastTest spectral101Entry14 fastRecip14 localWholeZ14=true
  whole15 : wholeZFastTest spectral101Entry15 fastRecip15 localWholeZ15=true
  whole16 : wholeZFastTest spectral101Entry16 fastRecip16 localWholeZ16=true
  cubicLow : ((wholeZW_Small.take 7).all fun t=>cubicWitnessBanksPassed t.1 t.2.2)=true
  cubic7 : cubicFastPassed spectral101Entry7 fastRecip7 localCubic7=true
  cubic8 : cubicFastPassed spectral101Entry8 fastRecip8 localCubic8=true
  cubic9 : cubicFastPassed spectral101Entry9 fastRecip9 localCubic9=true
  cubic10 : cubicFastPassed spectral101Entry10 fastRecip10 localCubic10=true
  cubic11 : cubicFastPassed spectral101Entry11 fastRecip11 localCubic11=true
  cubic12 : cubicFastPassed spectral101Entry12 fastRecip12 localCubic12=true
  cubic13 : cubicFastPassed spectral101Entry13 fastRecip13 localCubic13=true
  cubic14 : cubicFastPassed spectral101Entry14 fastRecip14 localCubic14=true
  cubic15 : cubicFastPassed spectral101Entry15 fastRecip15 localCubic15=true
  cubic16 : cubicFastPassed spectral101Entry16 fastRecip16 localCubic16=true

/-- The coverage is the same stored order as the normalized projection.
Every local record is proved; the dependent lookup does not search for
a new root or select a different field. -/
def aaAllComponents_of_replays (s : AAJointSReplays) (h : AAWholeFiberReplays) :
    AALocalZWReceipts := by
  let data : List (Sigma AAComponentZWReceipts) := [
    ⟨spectral101Entry0,
      aaComponent_of_paid_wholeSlow spectral101Entry0 localWholeZ0 (aaAllPaidFZero s spectral101Entry0 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry0,localWholeZ0,localCubic0) (by simp [wholeZW_Small]))
        (aaCubicBanks_unit spectral101Entry0 localCubic0 (List.all_eq_true.mp h.cubicLow (spectral101Entry0,localWholeZ0,localCubic0) (by simp [wholeZW_Small])))⟩,
    ⟨spectral101Entry1,
      aaComponent_of_paid_wholeSlow spectral101Entry1 localWholeZ1 (aaAllPaidFZero s spectral101Entry1 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry1,localWholeZ1,localCubic1) (by simp [wholeZW_Small]))
        (aaCubicBanks_unit spectral101Entry1 localCubic1 (List.all_eq_true.mp h.cubicLow (spectral101Entry1,localWholeZ1,localCubic1) (by simp [wholeZW_Small])))⟩,
    ⟨spectral101Entry2,
      aaComponent_of_paid_wholeSlow spectral101Entry2 localWholeZ2 (aaAllPaidFZero s spectral101Entry2 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry2,localWholeZ2,localCubic2) (by simp [wholeZW_Small]))
        (aaCubicBanks_unit spectral101Entry2 localCubic2 (List.all_eq_true.mp h.cubicLow (spectral101Entry2,localWholeZ2,localCubic2) (by simp [wholeZW_Small])))⟩,
    ⟨spectral101Entry3,
      aaComponent_of_paid_wholeSlow spectral101Entry3 localWholeZ3 (aaAllPaidFZero s spectral101Entry3 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry3,localWholeZ3,localCubic3) (by simp [wholeZW_Small]))
        (aaCubicBanks_unit spectral101Entry3 localCubic3 (List.all_eq_true.mp h.cubicLow (spectral101Entry3,localWholeZ3,localCubic3) (by simp [wholeZW_Small])))⟩,
    ⟨spectral101Entry4,
      aaComponent_of_paid_wholeSlow spectral101Entry4 localWholeZ4 (aaAllPaidFZero s spectral101Entry4 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry4,localWholeZ4,localCubic4) (by simp [wholeZW_Small]))
        (aaCubicBanks_unit spectral101Entry4 localCubic4 (List.all_eq_true.mp h.cubicLow (spectral101Entry4,localWholeZ4,localCubic4) (by simp [wholeZW_Small])))⟩,
    ⟨spectral101Entry5,
      aaComponent_of_paid_wholeSlow spectral101Entry5 localWholeZ5 (aaAllPaidFZero s spectral101Entry5 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry5,localWholeZ5,localCubic5) (by simp [wholeZW_Small]))
        (aaCubicBanks_unit spectral101Entry5 localCubic5 (List.all_eq_true.mp h.cubicLow (spectral101Entry5,localWholeZ5,localCubic5) (by simp [wholeZW_Small])))⟩,
    ⟨spectral101Entry6,
      aaComponent_of_paid_wholeSlow spectral101Entry6 localWholeZ6 (aaAllPaidFZero s spectral101Entry6 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry6,localWholeZ6,localCubic6) (by simp [wholeZW_Small]))
        (aaCubicBanks_unit spectral101Entry6 localCubic6 (List.all_eq_true.mp h.cubicLow (spectral101Entry6,localWholeZ6,localCubic6) (by simp [wholeZW_Small])))⟩,
    ⟨spectral101Entry7,
      aaComponent_of_paid_wholeSlow spectral101Entry7 localWholeZ7 (aaAllPaidFZero s spectral101Entry7 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry7,localWholeZ7,localCubic7) (by simp [wholeZW_Small]))
        (aaCubicFast_unit spectral101Entry7 fastRecip7 localCubic7 h.cubic7)⟩,
    ⟨spectral101Entry8,
      aaComponent_of_paid_wholeSlow spectral101Entry8 localWholeZ8 (aaAllPaidFZero s spectral101Entry8 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeSmall (spectral101Entry8,localWholeZ8,localCubic8) (by simp [wholeZW_Small]))
        (aaCubicFast_unit spectral101Entry8 fastRecip8 localCubic8 h.cubic8)⟩,
    ⟨spectral101Entry9,
      aaComponent_of_paid_wholeFast spectral101Entry9 localWholeZ9 fastRecip9 (aaAllPaidFZero s spectral101Entry9 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeMed ((spectral101Entry9,localWholeZ9,localCubic9),fastRecip9) (by simp [wholeMedCheckedRows,wholeZW_MedA,wholeZW_MedB]))
        (aaCubicFast_unit spectral101Entry9 fastRecip9 localCubic9 h.cubic9)⟩,
    ⟨spectral101Entry10,
      aaComponent_of_paid_wholeFast spectral101Entry10 localWholeZ10 fastRecip10 (aaAllPaidFZero s spectral101Entry10 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeMed ((spectral101Entry10,localWholeZ10,localCubic10),fastRecip10) (by simp [wholeMedCheckedRows,wholeZW_MedA,wholeZW_MedB]))
        (aaCubicFast_unit spectral101Entry10 fastRecip10 localCubic10 h.cubic10)⟩,
    ⟨spectral101Entry11,
      aaComponent_of_paid_wholeFast spectral101Entry11 localWholeZ11 fastRecip11 (aaAllPaidFZero s spectral101Entry11 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeMed ((spectral101Entry11,localWholeZ11,localCubic11),fastRecip11) (by simp [wholeMedCheckedRows,wholeZW_MedA,wholeZW_MedB]))
        (aaCubicFast_unit spectral101Entry11 fastRecip11 localCubic11 h.cubic11)⟩,
    ⟨spectral101Entry12,
      aaComponent_of_paid_wholeFast spectral101Entry12 localWholeZ12 fastRecip12 (aaAllPaidFZero s spectral101Entry12 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeMed ((spectral101Entry12,localWholeZ12,localCubic12),fastRecip12) (by simp [wholeMedCheckedRows,wholeZW_MedA,wholeZW_MedB]))
        (aaCubicFast_unit spectral101Entry12 fastRecip12 localCubic12 h.cubic12)⟩,
    ⟨spectral101Entry13,
      aaComponent_of_paid_wholeFast spectral101Entry13 localWholeZ13 fastRecip13 (aaAllPaidFZero s spectral101Entry13 (by simp [spectral101Entries])) (List.all_eq_true.mp h.wholeMed ((spectral101Entry13,localWholeZ13,localCubic13),fastRecip13) (by simp [wholeMedCheckedRows,wholeZW_MedA,wholeZW_MedB]))
        (aaCubicFast_unit spectral101Entry13 fastRecip13 localCubic13 h.cubic13)⟩,
    ⟨spectral101Entry14,
      aaComponent_of_paid_wholeFast spectral101Entry14 localWholeZ14 fastRecip14 (aaAllPaidFZero s spectral101Entry14 (by simp [spectral101Entries])) h.whole14
        (aaCubicFast_unit spectral101Entry14 fastRecip14 localCubic14 h.cubic14)⟩,
    ⟨spectral101Entry15,
      aaComponent_of_paid_wholeFast spectral101Entry15 localWholeZ15 fastRecip15 (aaAllPaidFZero s spectral101Entry15 (by simp [spectral101Entries])) h.whole15
        (aaCubicFast_unit spectral101Entry15 fastRecip15 localCubic15 h.cubic15)⟩,
    ⟨spectral101Entry16,
      aaComponent_of_paid_wholeFast spectral101Entry16 localWholeZ16 fastRecip16 (aaAllPaidFZero s spectral101Entry16 (by simp [spectral101Entries])) h.whole16
        (aaCubicFast_unit spectral101Entry16 fastRecip16 localCubic16 h.cubic16)⟩

  ]
  have c : data.map Sigma.fst=spectral101Entries := rfl
  intro a ha
  exact Classical.choice (by
    rw [←c] at ha
    obtain ⟨⟨b,v⟩,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨v⟩)

variable {K : Type} [Field K] [CharZero K]

/-- Literal original-order contradiction with all physical and finite
assumptions exposed; this theorem adds no compiler axiom. -/
theorem actual_guarded_AA_no_order_of_all_fiber_replays
    (s : AAJointSReplays) (h : AAWholeFiberReplays)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False :=
  actual_guarded_AA_no_order_of_component_receipts s (aaAllComponents_of_replays s h)
    ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2

#print axioms aaAllComponents_of_replays
#print axioms actual_guarded_AA_no_order_of_all_fiber_replays

end
end RKResearch.Certified.MixedResidue.AAFour
end
