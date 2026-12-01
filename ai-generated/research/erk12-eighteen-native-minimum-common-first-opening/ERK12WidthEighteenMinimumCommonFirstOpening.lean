module
public import ERK12WidthEighteenMinimumEarlyLivingFixed
public import ERK12WidthEighteenMinimumCommonCardinalTrace
public import ERK12WidthEighteenMinimumCommonPairGeometry
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Every actual common fixed root appears by the strict pre-marker
cut, first as a loud raw row. Its own common cardinal is transverse
to that first input relation. The globally selected living D-root is
used only for two *whole prefix* tests; the local duplicate test
uses the later same-label living row, not a guessed earlier donor. -/
theorem actual_minimum_common_root_transverse_opening
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    (Qne : Q≠0) (Qdeg : Q.natDegree≤2)
    {a : ℝ} (ar : originalLobattoClockD a=0) (qr : Q.eval a=0) :
    ∃ p : ℝ[X],p.degree < (2:WithBot ℕ) ∧
      (X-C a)*p= -(C ((132:ℝ)^3)*Q) ∧
      ∃ i∈minimumEightPrefixRows M,nodes A i=a ∧ b i=0 ∧ w i≠0 ∧
        (∀ k : Fin 18,k < i → ¬live U k → nodes A k≠a) ∧
        (cardinalInput a).eval a+p.eval a*w i≠0 ∧
        ∀ k∈minimumEightPrefixRows M,i < k → nodes A k=a → b k≠0 ∧ w k=0 := by
  let R := minimumEightPrefixRows M
  let c := nodes A
  let cut : Fin 18 := 12
  have ext := (minimum_eight_prefix_rows_actual M).2
  have flags := actual_minimum_prefix_numerator_flags strict ho f6 last D F prot Head w4 quiet
    M marker gU rel
  obtain ⟨p,pd,comp⟩ := minimum_common_quadratic_head_companion Qne Qdeg qr
  obtain ⟨l,lR,lb,lw,lr⟩ :=
    actual_minimum_early_living_fixed_root strict ho f6 last D F prot Head inside w4 M marker gU rel
  let S := R.filter (fun j=>c j=a)
  let read (j : Fin 18) := (cardinalInput a).eval a+p.eval a*w j
  have a0 : a≠0 := by intro zero; rw [zero] at ar; norm_num [originalLobattoClockD] at ar
  have a1 : a≠1 := by intro one; rw [one] at ar; norm_num [originalLobattoClockD] at ar
  have before_at (j : Fin 18) (pre : j.val < 12) (outside : ¬live U j)
      (eq : c j=a) : j∈S := by
    have j0 : j≠0 := by
      intro zero
      have z : nodes A j=a := eq
      rw [zero,minimum_strict_origin_clock_zero strict] at z
      exact a0 z.symm
    exact Finset.mem_filter.mpr ⟨(minimum_eight_prefix_rows_iff last prot M j).mpr
      ⟨pre,j0,outside⟩,eq⟩
  have cannot_whole (own : ∀ j∈S,read j=0) : False := by
    obtain ⟨P,_,trace⟩ := actual_minimum_common_cardinal_prefix_trace strict prot Head M
      marker gU rel ar pd comp (inputStop:=cut) (outputStop:=cut) (by decide) (by decide)
        (fun j pre out eq=>own j (before_at j pre out eq))
    have e := trace l (show l < cut from (ext l lR).1) (ext l lR).2.2
    rw [lw,mul_zero] at e
    exact cardinal_input_primitive_nonzero a (c l) ar lr e
  have Snonempty : S.Nonempty := by
    by_contra none
    exact cannot_whole (fun j jm=>(none ⟨j,jm⟩).elim)
  let i := S.min' Snonempty
  have iS : i∈S := Finset.min'_mem _ _
  obtain ⟨iR,ia⟩ := Finset.mem_filter.mp iS
  have earliest (k : Fin 18) (ki : k < i) (outside : ¬live U k) : c k≠a := by
    intro e
    have range : k.val < 12 := (show k.val < i.val from ki).trans (ext i iR).1
    exact (not_lt_of_ge (Finset.min'_le S k (before_at k range outside e))) ki
  let after : Fin 18 := ⟨i.val+1,by have lo:=(ext i iR).1; omega⟩
  have iAfter : i < after := Nat.lt_succ_self _
  obtain ⟨P,_,trace⟩ := actual_minimum_common_cardinal_prefix_trace strict prot Head M marker gU
    rel ar pd comp (inputStop:=i) (outputStop:=after) (ext i iR).1.le (by exact le_rfl)
    (fun k ki outside e=>(earliest k ki outside e).elim)
  have wi : w i≠0 := by
    intro gone
    have e := trace i iAfter (ext i iR).2.2
    have own : nodes A i=a := ia
    rw [own,gone,mul_zero] at e
    exact cardinal_input_primitive_nonzero a a ar ar e
  have bi : b i=0 := by
    by_contra h
    have unit : nodes A i≠1 := fun e=>a1 (ia.symm.trans e)
    exact wi (F.pure_off_unit (zeroSpace_mono A (by decide : 4≤6) w4) h unit)
  have laterLiving (k : Fin 18) (kR : k∈R) (ik : i < k) (ka : c k=a) : b k≠0 ∧ w k=0 := by
    rcases actual_minimum_common_pair_raw_living strict ho f6 F Head w4 quiet M flags
      iR kR (ne_of_lt ik) (ia.trans ka.symm) with h|h
    · exact h.2.2
    · exact (h.2.2.1 bi).elim
  have transverse : read i≠0 := by
    intro compatible
    let V := S.filter (fun k=>i < k)
    by_cases hasMore : V.Nonempty
    · let j := V.min' hasMore
      obtain ⟨jS,ij⟩ := Finset.mem_filter.mp (Finset.min'_mem V hasMore)
      obtain ⟨jR,ja⟩ := Finset.mem_filter.mp jS
      have own (k : Fin 18) (pre : k < j) (outside : ¬live U k) (eq : c k=a) : read k=0 := by
        have kk : k.val < 12 := (show k.val < j.val from pre).trans (ext j jR).1
        have kS := before_at k kk outside eq
        by_cases tie : k=i
        · rwa [tie]
        have ik : i < k := lt_of_le_of_ne (Finset.min'_le S k kS) (Ne.symm tie)
        exact ((not_lt_of_ge (Finset.min'_le V k (Finset.mem_filter.mpr ⟨kS,ik⟩))) pre).elim
      let afterJ : Fin 18 := ⟨j.val+1,by have lo:=(ext j jR).1; omega⟩
      have contact : j < afterJ := Nat.lt_succ_self _
      obtain ⟨P,_,trace⟩ := actual_minimum_common_cardinal_prefix_trace strict prot Head M marker gU
        rel ar pd comp (inputStop:=j) (outputStop:=afterJ) (ext j jR).1.le (by exact le_rfl) own
      have e := trace j contact (ext j jR).2.2
      have matchJ : nodes A j=a := ja
      rw [matchJ,(laterLiving j jR ij ja).2,mul_zero] at e
      exact cardinal_input_primitive_nonzero a a ar ar e
    · apply cannot_whole
      intro k kS
      have tie : k=i := by
        by_contra ne
        have ik : i < k := lt_of_le_of_ne (Finset.min'_le S k kS) (Ne.symm ne)
        exact hasMore ⟨k,Finset.mem_filter.mpr ⟨kS,ik⟩⟩
      rwa [tie]
  exact ⟨p,pd,comp,i,iR,ia,bi,wi,earliest,transverse,laterLiving⟩

#print axioms actual_minimum_common_root_transverse_opening

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
