module
public import ERK12WidthEighteenMinimumQZeroFirstContact
public import ERK12WidthEighteenMinimumGradeSevenCausalTrace
public import ERK12WidthEighteenMinimumQZeroGradeSevenAliasActual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

theorem minimum_qzero_second_input_head_match
    (strict : ∀ i k,i≤k→A i k=0)
    {t : Fin 18} (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i j : Fin 18} (C : FirstTwoCompletions (minimumEightPrefixRows M) (nodes A) i j)
    {S : Finset ℝ} {P : ℝ[X]}
    (profile : MinimumQZeroOpeningProfile (minimumEightPrefixRows M) (nodes A) w i S P)
    {k : Fin 18} (pre : k < j) (outside : ¬live U k) :
    nodes A k=0 ∨ nodes A k=nodes A i ∨ w k=P.eval (nodes A k) := by
  by_cases k0 : k=0
  · exact Or.inl (k0 ▸ minimum_strict_origin_clock_zero strict)
  by_cases a : nodes A k=nodes A i
  · exact Or.inr (Or.inl a)
  have notFirst : k≠i := fun h=>a (h ▸ rfl)
  have ext := (minimum_eight_prefix_rows_actual M).2
  have jj := (ext j (mem_completion_rows.mp C.nextMem).1).1
  have kk : k.val < 12 := (show k.val < j.val from pre).trans jj
  have kR := (minimum_eight_prefix_rows_iff last prot M k).mpr ⟨kk,k0,outside⟩
  have model := minimum_late_qzero_actual_exterior_prefix marker.originalLate gU rel kk outside
  exact model.imp id (fun root=>Or.inr (profile.fresh k kR
    (fun comp=>(not_lt_of_ge (C.next k comp notFirst)) pre) ((profile.model _).mpr root)))

/-- The second original fixed-clock completion pays the F7 cross.
The true X and first-completed-label factors clear both a previous
completion and any numeric zero, in either chronology branch. -/
theorem actual_minimum_qzero_second_contact
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i j : Fin 18} (C : FirstTwoCompletions (minimumEightPrefixRows M) (nodes A) i j)
    (ir : originalLobattoClockD (nodes A i)=0) (jr : originalLobattoClockD (nodes A j)=0)
    {S : Finset ℝ} {P : ℝ[X]}
    (profile : MinimumQZeroOpeningProfile (minimumEightPrefixRows M) (nodes A) w i S P) :
    let f := X*(X-Polynomial.C (nodes A i))*P
    let H := primitive (X*fixedLobattoFive ℝ)
    (primitive f).eval (nodes A i)*H.eval (nodes A j)-
      (primitive f).eval (nodes A j)*H.eval (nodes A i)=0 := by
  dsimp only
  let c := nodes A
  let q : ℝ[X] := X*(X-Polynomial.C (c i))
  let f := q*P
  obtain ⟨iR,a,aR,ai,ac⟩ := mem_completion_rows.mp C.firstMem
  obtain ⟨jR,z,zR,zj,zc⟩ := mem_completion_rows.mp C.nextMem
  have ext := (minimum_eight_prefix_rows_actual M).2
  have jb := (ext j jR).1
  obtain ⟨_,indep⟩ := actual_minimum_prefix_exterior_reads strict ho f6 last D F prot Head
    w4 quiet M marker gU rel
  have aiDiff := (indep a aR i iR (ne_of_lt ai) ac).2
  have zjDiff := (indep z zR j jR (ne_of_lt zj) zc).2
  obtain ⟨u,u4,ut⟩ := actual_minimum_visible_quartic_has_terminal_read F Head inside w4
  have spread := (actual_minimum_visible_quartic_exact_grade_seven strict ho f6 last D F u4 ut).2
  have qd : q.natDegree ≤ 2 :=
    natDegree_mul_le_of_le (by rw [natDegree_X]) (natDegree_X_sub_C_le _)
  have fd : f.natDegree ≤ 6 := natDegree_mul_le_of_le qd profile.degree
  have hd : (-q).degree < (3:WithBot ℕ) := by
    rw [degree_neg]
    exact (degree_le_of_natDegree_le qd).trans_lt (by decide)
  let gIn := evalNodes A f+weightedEval c w (-q)
  have erased (k : Fin 18) (ki : k.val < j.val) (off : ¬live U k) : gIn k=0 := by
    simp only [gIn,Pi.add_apply,evalNodes_apply,weightedEval_apply]
    change f.eval (c k)+(-q).eval (c k)*w k=0
    rcases minimum_qzero_second_input_head_match strict last prot M marker gU rel C profile ki off with
      zero|firstClock|fit
    · rw [show c k=0 from zero]
      simp [f,q]
    · rw [show c k=c i from firstClock]
      simp [f,q]
    · rw [fit]
      simp only [f,eval_mul,eval_neg]
      ring
  obtain ⟨mask,maskU,matchMask⟩ := actual_minimum_uniform_literal_prefix_match prot M gIn jb.le erased
  have matchAll : ∃ u∈U,∀ k : Fin 18,k < j → u k=f.eval (c k)+(-q).eval (c k)*w k := by
    refine ⟨mask,maskU,fun k ki=>?_⟩
    have matchAt := matchMask k ki
    simpa only [gIn,Pi.add_apply,evalNodes_apply,weightedEval_apply] using matchAt
  let after : Fin 18 := ⟨j.val+1,by omega⟩
  have ja : j < after := Nat.lt_succ_self _
  have ia : i < after := C.ordered.trans ja
  obtain ⟨G,Gd,Galias,W,_,out⟩ := minimum_actual_grade_seven_causal_trace strict ho Head spread
    (inputStop:=j) (outputStop:=after) (by exact le_rfl) f (-q) fd hd matchAll
  have firstA := out a (ai.trans ia) (ext a aR).2.2
  have firstI := out i ia (ext i iR).2.2
  rw [ac] at firstA
  have ga := (independent_completion_sum_pair_zero aiDiff firstA firstI).1
  have secondZ := out z (zj.trans ja) (ext z zR).2.2
  have secondJ := out j ja (ext j jR).2.2
  rw [zc] at secondZ
  have gz := (independent_completion_sum_pair_zero zjDiff secondZ secondJ).1
  have degree : (G-primitive f).natDegree ≤ 7 :=
    natDegree_sub_le_of_le Gd (primitive_natDegree_le fd)
  have cross := actual_minimum_grade_seven_scalar_alias_cross strict ho degree Galias ir jr
  rw [eval_sub,eval_sub,ga,gz,zero_sub,zero_sub] at cross
  change (primitive f).eval (c i)*(primitive (X*fixedLobattoFive ℝ)).eval (c j)-
    (primitive f).eval (c j)*(primitive (X*fixedLobattoFive ℝ)).eval (c i)=0
  linear_combination -cross

#print axioms minimum_qzero_second_input_head_match
#print axioms actual_minimum_qzero_second_contact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
