module
public import ERK12WidthEighteenMinimumLiveOriginSevenScores
public import ERK12WidthEighteenMinimumSevenScoreLift

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- Actual sharp separation for an early original score load.
The masked polynomial is in original E5 with exactly its original
scalar model. All predecessors of the receiver vanish literally,
so its exact legal grade-six observation pays the primitive. -/
theorem actual_minimum_seven_score_early_primitive_zero
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (S : Finset (Fin 18)) (seven : S.card=7) (inj : Set.InjOn (nodes A) S)
    (live : ∀ i∈S,b i≠0) (off : ∀ i∈S,nodes A i≠1)
    {x : Fin 18} (atX : x∈S)
    (previous : ∀ i∈S,i< x → i≠0 → quadraticSeed A b i≠0)
    (P : K[X]) (degree : P.natDegree≤ 5) (pOrigin : P.eval 0=0)
    (pActive : ∀ i∈S,i≠0 → quadraticSeed A b i≠0 → P.eval (nodes A i)=0) :
    (primitive P).eval (nodes A x)=0 := by
  have atZero : P.eval (nodes A 0)=0 := by
    rwa [minimum_strict_origin_clock_zero strict]
  have pPaid (i : Fin 18) (iS : i∈S) (ih : quadraticSeed A b i≠0) :
      P.eval (nodes A i)=0 := by
    by_cases z : i=0
    · rwa [z]
    · exact pActive i iS z ih
  let u := scorePad S (evalNodes A P)
  obtain ⟨_,pure⟩ := actual_minimum_seven_scores_lift_masked_quintic strict ho f6 D F S seven inj
    (fun i hi=>Or.inl (live i hi)) off P degree pPaid
  have pre (i : Fin 18) (before : i.val< x.val) : u i=0 := by
    change scorePad S (evalNodes A P) i=0
    by_cases here : i∈S
    · rw [score_pad_at,ite_eq_left here,evalNodes_apply]
      by_cases z : i=0
      · rwa [z]
      · exact pActive i here z (previous i here before z)
    · rw [score_pad_at,ite_eq_right here]
  have av := causal_mat strict x u pre
  have both := (zeroSpace A 6).add_mem (mat_zeroSpace_charZero A 5 pure)
    (primitive_defect A P degree)
  change mat A (u-evalNodes A P)+(mat A (evalNodes A P)-evalNodes A (primitive P))
    ∈zeroSpace A 6 at both
  rw [map_sub,sub_add_sub_cancel] at both
  have res := F.pure_off_unit both (live x atX) (off x atX)
  change mat A u x-(primitive P).eval (nodes A x)=0 at res
  rwa [av,zero_sub,neg_eq_zero] at res

#print axioms actual_minimum_seven_score_early_primitive_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
