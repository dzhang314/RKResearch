module
public import ERK12QZeroPairFactor
public import ERK12WidthEighteenMinimumLiteralMaskPrefixPayment
public import ERK12WidthEighteenMinimumQZeroOpeningProfile
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

theorem minimum_qzero_first_input_head_match
    (strict : ∀ i k,i≤k→A i k=0)
    {t : Fin 18} (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i j : Fin 18} (C : FirstTwoCompletions (minimumEightPrefixRows M) (nodes A) i j)
    {S : Finset ℝ} {P : ℝ[X]}
    (profile : MinimumQZeroOpeningProfile (minimumEightPrefixRows M) (nodes A) w i S P)
    {k : Fin 18} (pre : k < i) (outside : ¬live U k) :
    nodes A k=0 ∨ w k=P.eval (nodes A k) := by
  by_cases k0 : k=0
  · exact Or.inl (k0 ▸ minimum_strict_origin_clock_zero strict)
  have ext := (minimum_eight_prefix_rows_actual M).2
  have ii := (ext i (mem_completion_rows.mp C.firstMem).1).1
  have kk : k.val < 12 := (show k.val < i.val from pre).trans ii
  have kR := (minimum_eight_prefix_rows_iff last prot M k).mpr ⟨kk,k0,outside⟩
  have reads := minimum_late_qzero_actual_exterior_prefix marker.originalLate gU rel kk outside
  exact reads.imp id (fun root=>profile.fresh k kR
    (fun comp=>(not_lt_of_ge (C.first k comp)) pre) ((profile.model _).mpr root))

/-- The first real fixed-clock completion pays the actual quintic
XP primitive into an affine quotient times (x−a)P. An exterior
zero preceding it forces the affine quotient's constant to vanish;
if that clock is absent, no zero-anchor on the quotient is imputed. -/
theorem actual_minimum_qzero_first_contact
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i j : Fin 18} (C : FirstTwoCompletions (minimumEightPrefixRows M) (nodes A) i j)
    {S : Finset ℝ} {P : ℝ[X]}
    (profile : MinimumQZeroOpeningProfile (minimumEightPrefixRows M) (nodes A) w i S P) :
    ∃ L : ℝ[X],L.natDegree ≤ 1 ∧ (primitive (X*P)).eval (nodes A i)=0 ∧
      (∀ x∈S,(primitive (X*P)).eval x=(x-nodes A i)*P.eval x*L.eval x) ∧
      ((∃ k∈minimumEightPrefixRows M,k < i ∧ nodes A k=0) → L.eval 0=0) := by
  let R := minimumEightPrefixRows M
  let c := nodes A
  obtain ⟨iR,l,lR,li,lc⟩ := mem_completion_rows.mp C.firstMem
  have ext := (minimum_eight_prefix_rows_actual M).2
  have ir := (ext i iR).1
  have ioff := (ext i iR).2.2
  have loff := (ext l lR).2.2
  obtain ⟨zeroRead,indep⟩ :=
    actual_minimum_prefix_exterior_reads strict ho f6 last D F prot Head w4 quiet M marker gU rel
  obtain ⟨notZero,unequal⟩ := indep l lR i iR (ne_of_lt li) lc
  let after : Fin 18 := ⟨i.val+1,by omega⟩
  have ia : i < after := Nat.lt_succ_self _
  have sw : after.val ≤ i.val+1 := le_rfl
  have degree : (X*P).natDegree ≤ 5 :=
    natDegree_mul_le_of_le (by rw [natDegree_X]) profile.degree
  have dh : (-X:ℝ[X]).degree < (2:WithBot ℕ) := by simp [degree_neg,degree_X]
  have input (k : Fin 18) (ki : k < i) (kx : ¬live U k) :
      (X*P).eval (c k)+(-X:ℝ[X]).eval (c k)*w k=0 := by
    simp only [eval_mul,eval_neg,eval_X]
    rcases minimum_qzero_first_input_head_match strict last prot M marker gU rel C profile ki kx with z|eq
    · rw [show c k=0 from z]
      ring
    · rw [eq]
      ring
  obtain ⟨Q,Qd,trace⟩ := actual_minimum_literal_exterior_primitive_payment strict prot Head M
    (inputStop:=i) (outputStop:=after) ir.le sw (X*P) (-X) degree dh input
  have r1 := trace l (li.trans ia) loff
  have r2 := trace i ia ioff
  rw [lc] at r1
  obtain ⟨pr,Qzero⟩ := independent_completion_pair_zero unequal r1 r2
  have qd : Q.natDegree ≤ 2 := by
    by_cases z : Q=0
    · simp [z]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt z).mpr Qd)
  obtain ⟨L,Ld,factor⟩ := completion_quadratic_factor qd Qzero
  refine ⟨L,Ld,pr,?_,?_⟩
  · intro x hx
    obtain ⟨k,kR,ki,kc,kw⟩ := profile.paid x hx
    have read := trace k (ki.trans ia) (ext k kR).2.2
    rw [kc,kw,factor,eval_mul,eval_sub,eval_X,eval_C] at read
    rw [read]
    ring
  · rintro ⟨k,kR,ki,kz⟩
    have kn := zeroRead k kR kz
    have read := trace k (ki.trans ia) (ext k kR).2.2
    have origin : (primitive (X*P)).eval 0=0 := by
      rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
    rw [kz,origin,factor,eval_mul,eval_sub,eval_X,eval_C,zero_sub] at read
    exact (mul_eq_zero.mp ((mul_eq_zero.mp read.symm).resolve_right kn)).resolve_left
      (neg_ne_zero.mpr (fun e=>notZero (lc.trans e)))

#print axioms minimum_qzero_first_input_head_match
#print axioms actual_minimum_qzero_first_contact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
