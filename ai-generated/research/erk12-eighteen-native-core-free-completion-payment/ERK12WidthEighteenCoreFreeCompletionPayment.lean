module
public import ERK12WidthEighteenActualMixedNextPrimitive

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A paid scalar primitive at a genuine completed original model
fibre vanishes if the core is zero and the two same-clock head
reads differ. No new ordinate or weight is chosen. -/
theorem actual_core_free_paid_completion_zero
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {inputStop outputStop : Fin 18} (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (coreZero : sharpRawAnchoredBalanced A b=⊥)
    (f : K[X]) (degree : f.natDegree≤5)
    {u : Fin 18 → K} (pure : u∈zeroSpace A 5)
    (clear : ∀ k : Fin 18,k < inputStop → u k=f.eval (nodes A k))
    {a : K} {i j : Fin 18} (beforeI : i < outputStop) (beforeJ : j < outputStop)
    (iA : nodes A i=a) (jA : nodes A j=a) (different : w i≠w j) :
    (primitive f).eval a=0 := by
  obtain ⟨v,vg,P,_,trace⟩ := actual_all_raw_prefix_primitive_shadow_of_quintic_one_extra
    strict ho f6 allRaw step late line head f degree pure clear
  have vz : v=0 := by
    rw [coreZero,Submodule.mem_bot] at vg
    exact vg
  have I := trace i beforeI
  have J := trace j beforeJ
  rw [iA,vz,Pi.zero_apply,zero_add] at I
  rw [jA,vz,Pi.zero_apply,zero_add] at J
  have e : P.eval a*(w i-w j)=0 := by
    rw [mul_sub,←I,←J,sub_self]
  have pz := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr different)
  rwa [pz,zero_mul] at I

/-- A genuine polynomial move of degree <r belongs to the
actual original F5 in the one-head chain, with no reconstructed A. -/
theorem actual_quintic_head_polynomial_mem
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (P : K[X]) (degree : P.degree < (r:WithBot ℕ)) :
    weightedEval (nodes A) w P∈zeroSpace A 5 := by
  rw [pure,chain_eq_core_sup_moving,←weightedBand_eq_actual_clock_chain]
  exact Submodule.mem_sup_right (mem_weightedBand.mpr ⟨P,degree,rfl⟩)

#print axioms actual_core_free_paid_completion_zero
#print axioms actual_quintic_head_polynomial_mem

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
