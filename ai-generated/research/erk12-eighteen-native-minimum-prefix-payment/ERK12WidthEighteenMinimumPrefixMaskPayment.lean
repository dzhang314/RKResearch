module
public import ERK12WidthEighteenMinimumLiveHead
public import ERK12WidthEighteenReverseBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K}

/-- Any actual invariant minimum head polynomial with degree
below its chain length is a true grade-five defect. -/
theorem minimum_actual_quintic_head_polynomial_mem {r : ℕ}
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (P : K[X]) (degree : P.degree < (r:WithBot ℕ)) :
    weightedEval (nodes A) w P∈zeroSpace A 5 := by
  let T := diag (nodes A)
  have orbit := (clock_chain_le_iff (T:=T) (U:=U) (w:=w) (S:=zeroSpace A 5) r).mp Head.five.symm.le
  have into : chain T (⊥ : Submodule K (Fin 18→K)) w r ≤ zeroSpace A 5 :=
    (clock_chain_le_iff r).mpr ⟨bot_le,orbit.2⟩
  have move : weightedEval (nodes A) w P∈weightedBand (nodes A) w r :=
    mem_weightedBand.mpr ⟨P,degree,rfl⟩
  rw [weightedBand_eq_actual_clock_chain] at move
  exact into move

/-- The actual minimum rank-six chart pays the full one-row
primitive transition, without any removed or rewritten stage.
All incoming matched block corrections are combined in the
true invariant core. The outgoing representation is in the
actual F6 single-head frame, not the sharp rank-seven spill. -/
theorem actual_minimum_mixed_prefix_mask_payment
    (strict : ∀ i k,i ≤ k→A i k=0)
    {inputStop outputStop : Fin 18} (step : outputStop.val ≤ inputStop.val+1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (f p : K[X]) (fd : f.natDegree ≤ 5) (pd : p.degree < (r:WithBot ℕ))
    (blocks : ∀ a,blockMatch (nodes A) (evalNodes A f+weightedEval (nodes A) w p) U a inputStop.val) :
    ∃ v∈U,∃ P : K[X],P.degree < ((r+1:ℕ):WithBot ℕ) ∧
      ∀ i : Fin 18,i < outputStop →
        (primitive f).eval (nodes A i)=v i+P.eval (nodes A i)*w i := by
  let c := nodes A
  let g := weightedEval c w p
  have mask : MaskInvariant c U :=
    clock_mask_invariant (fun _ mem=>Head.stable (Submodule.mem_map_of_mem mem))
  choose corrections paidCorrections reads using blocks
  let u := assembleBlocks c corrections
  have uU : u∈U := assembleBlocks_mem c mask corrections paidCorrections
  have matchAll (i : Fin 18) (early : i.val < inputStop.val) :
      u i=(evalNodes A f+g) i := by
    change assembleBlocks c corrections i=_
    rw [assembleBlocks_apply,reads (c i) i early rfl]
  let d := (evalNodes A f+g)-u
  have g5 : g∈zeroSpace A 5 := minimum_actual_quintic_head_polynomial_mem Head p pd
  have adv : mat A (g-u)∈zeroSpace A 6 :=
    mat_zeroSpace_charZero A 5 ((zeroSpace A 5).sub_mem g5 (Head.inside uU))
  have track : mat A d-evalNodes A (primitive f)∈zeroSpace A 6 := by
    have steps : mat A d-evalNodes A (primitive f)=
        (mat A (evalNodes A f)-evalNodes A (primitive f))+mat A (g-u) := by
      simp only [d,map_sub,map_add]
      abel
    rw [steps]
    exact (zeroSpace A 6).add_mem (primitive_defect A f fd) adv
  have flip : evalNodes A (primitive f)-mat A d∈zeroSpace A 6 := by
    have e := (zeroSpace A 6).neg_mem track
    rwa [neg_sub] at e
  rw [Head.six] at flip
  obtain ⟨v,vU,P,pdeg,fit⟩ := HeadFiber.exists_poly flip
  refine ⟨v,vU,P,pdeg,fun i io=>?_⟩
  have out : mat A d i=0 := by
    apply causal_mat strict i d
    intro j ji
    have jfrom : j.val < inputStop.val := by
      change j.val < i.val at ji
      change i.val < outputStop.val at io
      omega
    have e := matchAll j jfrom
    change u j=(evalNodes A f+g) j at e
    change (evalNodes A f+g) j-u j=0
    rw [e,sub_self]
  have read := congrFun fit i
  change (primitive f).eval (nodes A i)-mat A d i=v i+weightedEval c w P i at read
  rw [out,sub_zero,weightedEval_apply] at read
  exact read

#print axioms minimum_actual_quintic_head_polynomial_mem
#print axioms actual_minimum_mixed_prefix_mask_payment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
