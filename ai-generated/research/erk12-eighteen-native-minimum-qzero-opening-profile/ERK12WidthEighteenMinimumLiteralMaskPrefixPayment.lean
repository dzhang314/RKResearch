module
public import ERK12WidthEighteenMinimumExactExteriorPrefix
public import ERK12WidthEighteenMinimumPrefixMaskPayment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint LiveCore
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The true uniform masks clear any actual prefix input
supported on their early slots, independently of its unknown
terminal component. The early living mask is one actual donor
plus its true terminal mate, not two individually removable axes. -/
theorem actual_minimum_uniform_literal_prefix_match
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} (M : MinimumThreeUnitPlacedMasks A b t U)
    (g : Fin 18→ℝ) {n : ℕ} (room : n ≤ 12)
    (silent : ∀ i : Fin 18,i.val < n → ¬live U i → g i=0) :
    ∃ v∈U,∀ i : Fin 18,i.val < n → v i=g i := by
  let S := minimumSilentRawSites A b
  let s := minimumUnitPairMask ℝ M.peer t
  let x := scorePad S g
  let y := if M.hasPair then g M.peer•s else 0
  have xU : x∈U := by
    rw [M.form]
    apply Submodule.mem_sup_left
    exact score_pad_mem_score_space S g
  have sEq (i : Fin 18) : s i=if i=M.peer∨i=t then 1 else 0 :=
    minimum_unit_pair_mask_at (ne_of_lt M.peerBefore)
  have yU : y∈U := by
    by_cases pair : M.hasPair
    · rw [show y=g M.peer•s from ite_eq_left pair]
      have eq := M.form
      rw [ite_eq_left pair] at eq
      have paid : s∈scoreSpace ℝ S⊔ℝ∙s :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self s)
      have take : s∈U := Eq.mp (congrArg (fun V : Submodule ℝ (Fin 18→ℝ)=>s∈V) eq.symm) paid
      exact U.smul_mem _ take
    · rw [show y=0 from ite_eq_right pair]
      exact U.zero_mem
  have pU : M.peer∈minimumLivingUnit A b := by rw [M.peers]; simp
  have peerNZ := ((minimum_mem_living_unit M.peer).mp pU).1
  have peerSilent : M.peer∉S := fun h=>peerNZ ((mem_minimumSilentRawSites M.peer).mp h).2.1
  refine ⟨x+y,U.add_mem xU yU,fun i early=>?_⟩
  have notT : i≠t := by
    intro h
    rw [h,prot.lastPhysical] at early
    have e := early.trans_le room
    exact (by decide : ¬(Fin.last 17).val < 12) e
  change scorePad S g i+y i=g i
  rw [score_pad_at]
  by_cases iS : i∈S
  · have noPeer : i≠M.peer := fun e=>peerSilent (e ▸ iS)
    rw [ite_eq_left iS]
    by_cases pair : M.hasPair
    · rw [show y=g M.peer•s from ite_eq_left pair,Pi.smul_apply,sEq,ite_eq_right (by simp [noPeer,notT]),
        smul_zero,add_zero]
    · rw [show y=0 from ite_eq_right pair,Pi.zero_apply,add_zero]
  · rw [ite_eq_right iS,zero_add]
    by_cases pick : M.hasPair∧i=M.peer
    · obtain ⟨pair,rfl⟩ := pick
      rw [show y=g M.peer•s from ite_eq_left pair,Pi.smul_apply,sEq,ite_eq_left (Or.inl rfl),smul_eq_mul,mul_one]
    · have off : ¬live U i := by
        intro h
        rcases (M.covered i).mp h with raw|⟨pair,whereAt⟩
        · exact iS raw
        · exact whereAt.elim (fun peer=>pick ⟨pair,peer⟩) notT
      rw [silent i early off]
      by_cases pair : M.hasPair
      · have noPeer : i≠M.peer := fun e=>pick ⟨pair,e⟩
        rw [show y=g M.peer•s from ite_eq_left pair,Pi.smul_apply,sEq,
          ite_eq_right (by simp [noPeer,notT]),smul_zero]
      · rw [show y=0 from ite_eq_right pair,Pi.zero_apply]

/-- Payment of the original primitive by the true pre-marker
exterior reads only. No numerical row is removed from the
actual strict input or the actual primitive output. -/
theorem actual_minimum_literal_exterior_primitive_payment
    (strict : ∀ i j,i ≤ j → A i j=0)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {inputStop outputStop : Fin 18} (room : inputStop.val ≤ 12)
    (step : outputStop.val ≤ inputStop.val+1)
    (f p : ℝ[X]) (fd : f.natDegree≤5) (pd : p.degree<(2:WithBot ℕ))
    (read : ∀ i : Fin 18,i < inputStop → ¬live U i →
      f.eval (nodes A i)+p.eval (nodes A i)*w i=0) :
    ∃ P : ℝ[X],P.degree<(3:WithBot ℕ) ∧
      ∀ i : Fin 18,i < outputStop → ¬live U i →
        (primitive f).eval (nodes A i)=P.eval (nodes A i)*w i := by
  let g := evalNodes A f+weightedEval (nodes A) w p
  obtain ⟨u,uU,matchAll⟩ := actual_minimum_uniform_literal_prefix_match prot M g room
    (fun i hi off=>by simpa only [g,Pi.add_apply,evalNodes_apply,weightedEval_apply] using read i hi off)
  obtain ⟨v,vU,P,pD,trace⟩ := actual_minimum_mixed_prefix_mask_payment strict step Head f p fd pd
    (fun a=>⟨u,uU,fun i hi _=>matchAll i hi⟩)
  refine ⟨P,pD,fun i ih ext=>?_⟩
  have e := trace i ih
  rwa [val_eq_zero_of_not_live ext vU,zero_add] at e

#print axioms actual_minimum_uniform_literal_prefix_match
#print axioms actual_minimum_literal_exterior_primitive_payment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
