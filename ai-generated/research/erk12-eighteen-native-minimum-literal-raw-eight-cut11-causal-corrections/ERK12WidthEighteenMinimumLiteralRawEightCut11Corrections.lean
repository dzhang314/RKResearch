module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11Projection
public import ERK12WidthEighteenMinimumLiteralRawEightCut11CausalCardinal
public import ERK12WidthEighteenMinimumLiteralRawEightCut11PureSevenProfile

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b v : Fin 18→K}

private theorem raw_eight_basis_leading (F : ℕ→Fin 3→K)
    (h : ∀ k j : Fin 3,F k.val j=if k=j then 1 else 0) :
    F 0 2=0 ∧ F 1 2=0 := by
  constructor
  · simpa using h 0 2
  · simpa using h 1 2

/-- Three physical scored-ray moments give the pointwise
quadratic correction to every original clipped advance. The
quadratic coefficient is not an arbitrary free stage function:
the two-lower-moment basis element pays an actual grade-seven
pure and hence the fixed JD-terminal profile at every allowed
coordinate. -/
theorem actual_raw_eight_cut11_clipped_corrections
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11)
    (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b) :
    ∃ p : Fin 18→Fin 3→K,
      (∀ P : K[X],P.natDegree≤5 → ∀ i : Fin 18,i=0 ∨ b i≠0 →
        rawEightClippedAdvance A b P i=∑ k : Fin 3,rawEightOffUnitMoment A b v k.val P*p i k) ∧
      ∃ γ : K,∀ i : Fin 18,i=0 ∨ b i≠0 →
        p i 2=γ*(primitive ((X:K[X])*fixedLobattoFive K)).eval (nodes A i) := by
  classical
  obtain ⟨_,_,support⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have prior (j : Fin 3) : ix j≠t := by
    intro e
    have q := congrArg (fun i : Fin 18=>i.val) (e.trans
      (actual_width_eighteen_last_active_eq_last strict ho last))
    have h := E.beforeThird j
    change (ix j).val=17 at q
    change (ix j).val≤(ix 2).val at h
    omega
  have root (j : Fin 3) : originalLobattoClockD (nodes A (ix j))=0 := by
    simpa only [originalLobattoClockD] using
      ((support (ix j) (prior j) (E.live j)).2.resolve_left (E.nonzero j))
  obtain ⟨B,dB,mB⟩ := actual_raw_eight_offunit_moment_basis (A:=A) (b:=b) (v:=v) strict ho f6 last axis raw eight
    vThree outside (fun j=>nodes A (ix j)) E.separate E.nonzero root
  let p (i : Fin 18) (k : Fin 3) := rawEightClippedAdvance A b (B k) i
  refine ⟨p,?_,?_⟩
  · intro P dP i allowed
    exact actual_raw_eight_clipped_read_from_moment_basis (A:=A) (b:=b) (v:=v)
      strict ho f6 last axis raw eight vThree outside B dB mB P dP i allowed
  · have lower := raw_eight_basis_leading (fun n j=>rawEightOffUnitMoment A b v n (B j)) mB
    have pure := actual_raw_eight_clipped_advance_seven (A:=A) (b:=b) (v:=v) strict ho f6 last axis raw eight
      vThree outside (B 2) (dB 2) lower.1 lower.2
    exact actual_raw_eight_cut11_pure_seven_profile (u:=rawEightClippedAdvance A b (B 2)) strict ho f6 last axis raw eight E cut pure

#print axioms actual_raw_eight_cut11_clipped_corrections

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
