module
public import ERK12WidthEighteenMinimumQZeroSecondContact
public import ERK12WidthEighteenMinimumQZeroAnchoredFirstContact

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Native input for the two exact scalar completions exits. The
alternative states two different actually paid reads, not a decision
about any virtual head value at an omitted clock. -/
structure MinimumQZeroScalarIngress (a x : ℝ) (P L : ℝ[X]) : Prop where
  firstRoot : originalLobattoClockD a=0
  nextRoot : originalLobattoClockD x=0
  separate : a≠x
  degree : P.natDegree ≤ 4
  nonzero : P≠0
  openingNonzero : ∀ y,originalLobattoClockD y=0 → P.eval y≠0
  firstScalar : (primitive (X*P)).eval a=0
  firstFactorDegree : L.natDegree ≤ 1
  firstRead : ∀ y,originalLobattoClockD y=0 →
    (primitive (X*P)).eval y=(y-a)*P.eval y*L.eval y
  cross :
    let f := X*(X-Polynomial.C a)*P
    let H := primitive (X*fixedLobattoFive ℝ)
    (primitive f).eval a*H.eval x-(primitive f).eval x*H.eval a=0
  actualAlternative : L.eval 0=0 ∨
    (primitive (P+Polynomial.C (P.eval 0)*fixedLobattoFive ℝ)).eval a=0

/-- The original strict real minimum three-unit Q=0 chart earns
both scalar completions and the complete literal zero split. The
finite scalar rank step is not assumed inside the construction. -/
theorem actual_real_minimum_qzero_scalar_ingress
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X])) :
    ∃ a x P L,MinimumQZeroScalarIngress a x P L := by
  obtain ⟨i,j,C,ir,jr⟩ := actual_real_minimum_qzero_first_two_completions strict ho f6
    last D F prot Head w4 quiet M marker gU rel
  obtain ⟨S,P,profile⟩ := actual_real_minimum_qzero_opening_profile strict ho f6 last D F prot
    Head w4 quiet M marker gU rel C.firstMem
  obtain ⟨L,Ld,first0,firstFit,earlyAnchor⟩ :=
    actual_minimum_qzero_first_contact strict ho f6 last D F prot Head w4 quiet M marker gU rel C profile
  have cross := actual_minimum_qzero_second_contact strict ho f6 last D F prot Head inside w4 quiet
    M marker gU rel C ir jr profile
  refine ⟨nodes A i,nodes A j,P,L,⟨ir,jr,C.different,profile.degree,profile.nonzero,?_,
    first0,Ld,?_,cross,?_⟩⟩
  · intro y hy
    exact profile.evaluated y ((profile.model y).mpr hy)
  · intro y hy
    exact firstFit y ((profile.model y).mpr hy)
  · by_cases zero : ∃ k∈minimumEightPrefixRows M,k < i ∧ nodes A k=0
    · exact Or.inl (earlyAnchor zero)
    · exact Or.inr (actual_minimum_qzero_anchored_first_contact strict ho f6 last D F prot Head w4 quiet
        M marker gU rel C profile zero)

#print axioms actual_real_minimum_qzero_scalar_ingress

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
