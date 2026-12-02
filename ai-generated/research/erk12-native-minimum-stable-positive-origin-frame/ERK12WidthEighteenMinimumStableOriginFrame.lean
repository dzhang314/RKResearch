module

public import ERK12WidthEighteenAlignedStableSevenExactMasks
public import ERK12WidthEighteenMinimumInvariantAnnihilator
public import ERK12WidthEighteenMinimumSaturatedRawMask

import Mathlib.Tactic.NormNum

@[expose] public section

/-! # A raw-origin frame without assuming seven physical zeros -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

structure MinimumStableOriginFrame (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18 → K)
    (t : Fin 18) (U : Submodule K (Fin 18 → K)) (w : Fin 18 → K) : Prop where
  delayed : MinimumAlignedDelayed A b t
  head : MinimumLiveHead A 2 U w
  core : U ≤ ghostSpace b
  quintic : w ∈ zeroSpace A 5
  nextQuintic : diag (nodes A) w ∈ zeroSpace A 5
  terminal : w t ≠ 0
  split : annih (treeSpace A 6) = back A b 4 ⊔ K ∙ diag b w
  rawMarkCap : (weightedSites (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b))).card ≤ 3
  model : ∃ P : K[X], P.degree < (3 : WithBot ℕ) ∧
    ∀ i, b i ≠ 0 → (minimumLegendreSix K).eval (nodes A i) +
      P.eval (nodes A i) * w i = 0

/-- Six or more original zeros and a genuine raw numerical origin
dimension give the delayed chart, a paid terminal-reading quintic,
and the actual Legendre/head equation at every original living site.
No assertion of saturation of the six-zero physical mask is made. -/
theorem actual_minimum_aligned_stable_positive_origin_frame
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b = 0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (many : 6 ≤ (physicalZeroSites b).card)
    (debit : WidthGhostRank A b 6 <
      finrank K (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18 → K))) :
    ∃ U w, MinimumStableOriginFrame A b t U w := by
  have absent : coordinate (K:=K) t ∉ treeSpace A 6 := by
    intro axis
    have eq := actual_minimum_literal_axis_raw_origin_free strict ho f6 last axis
    rw [eq] at debit
    exact (lt_irrefl _) debit
  have D := actual_minimum_aligned_delayed strict ho f6 last first absent
  obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
  have census := actual_minimum_stable_raw_high_census strict ho f6 same
  obtain ⟨three,rankTwo⟩ := census.2.2 many
  obtain ⟨r2,core⟩ := rankTwo H
  subst r
  have rawCore : U ≤ ghostSpace b := by rw [core]; exact inf_le_right
  have p := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) 2).mp H.five.ge
  have w5 : w ∈ zeroSpace A 5 := by
    have z := p.2 0 (by decide)
    rw [pow_zero] at z
    exact z
  have cw5 : diag (nodes A) w ∈ zeroSpace A 5 := by simpa only [pow_one] using p.2 1 (by decide)
  obtain ⟨v,vRaw,_,_,vLeg⟩ := actual_raw_six_unit_origin_of_rank_debit strict ho debit
  rw [H.six] at vLeg
  obtain ⟨g,gU,P,dP,eq⟩ := HeadFiber.exists_poly vLeg
  have model (i : Fin 18) (bi : b i ≠ 0) :
      (minimumLegendreSix K).eval (nodes A i) + P.eval (nodes A i) * w i = 0 := by
    have vi := (mul_eq_zero.mp (mem_ghostSpace.mp vRaw i)).resolve_left bi
    have gi := (mul_eq_zero.mp (mem_ghostSpace.mp (rawCore gU) i)).resolve_left bi
    have h := congrFun eq i
    simp only [Pi.sub_apply,Pi.add_apply,vi,gi,evalNodes_apply,weightedEval_apply,zero_sub,zero_add] at h
    rw [←h,add_neg_cancel]
  have L1 : (minimumLegendreSix K).eval 1 = 1 := by rw [minimum_legendre_six_eval]; norm_num
  have wt : w t ≠ 0 := by
    intro z
    have e := model t last.live
    rw [D.terminalUnit,L1,z,mul_zero,add_zero] at e
    exact one_ne_zero e
  let W := annih (treeSpace A 6)
  let B := back A b 4
  let ρ := diag b w
  have inc : B ≤ W := back_annih ho 6 4 (by decide)
  have rW : finrank K W = 5 := by
    have h := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at h
    change WidthTreeRank A 6 + finrank K W = 18 at h
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at h
    omega
  have rB : finrank K B = 4 := (D.measured.flagExact 4 (by decide)).1
  have ρW : ρ ∈ W := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)
    (Submodule.mem_map_of_mem w5)
  have ρt : ρ t ≠ 0 := mul_ne_zero last.live wt
  have ρN : ρ ∉ B := by
    intro inB
    rw [show B=back A b 4 from rfl,D.measured.backFull] at inB
    exact ρt (mem_zeroAt.mp inB).2
  have both : B ⊔ K ∙ ρ ≤ W := sup_le inc ((Submodule.span_singleton_le_iff_mem _ _).mpr ρW)
  have greater : B < B ⊔ K ∙ ρ := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro eq
    apply ρN
    rw [eq]
    exact (show K ∙ ρ ≤ B ⊔ K ∙ ρ from le_sup_right) (Submodule.mem_span_singleton_self ρ)
  have rBoth := Submodule.finrank_lt_finrank_of_lt greater
  have split : W = B ⊔ K ∙ ρ :=
    (Submodule.eq_of_le_of_finrank_le both (by omega)).symm
  have k6 : WidthGhostRank A b 6 = 3 := by
    change finrank K (zeroSpace A 6 ⊓ ghostSpace b : Submodule K (Fin 18→K)) = 3
    rw [←same]
    exact three
  have masks := ghost_inf_masked_annihilator_rank b (treeSpace A 6)
  rw [finrank_ghostSpace_eq_card] at masks
  have maskCap : finrank K (W.map (diag (ghostIndicator b))) ≤ 3 := by
    change finrank K (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18 → K)) +
      finrank K (W.map (diag (ghostIndicator b))) = (physicalZeroSites b).card at masks
    have cap := census.1
    omega
  have bandCap := Submodule.finrank_mono (Submodule.map_mono (f:=diag (ghostIndicator b)) inc)
  have maskBand : B.map (diag (ghostIndicator b)) =
      weightedBand (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b)) 4 := by
    change (back A b 4).map (diag (ghostIndicator b))=_
    rw [D.hBand 4 (by decide),masked_weightedBand_eq]
  rw [maskBand,weightedBand_rank_min] at bandCap
  have rawCap : (weightedSites (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b))).card ≤ 3 := by
    by_contra! over
    rw [min_eq_left (by omega : 4≤
      (weightedSites (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b))).card)] at bandCap
    omega
  exact ⟨U,w,D,H,rawCore,w5,cw5,wt,split,rawCap,P,dP,model⟩

/-- The positive raw-origin model fixes one common amplitude on
the living unit-clock fibre, even when that fibre has repeats. -/
theorem minimum_stable_origin_unit_amplitudes {t i : Fin 18}
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K} (F : MinimumStableOriginFrame A b t U w)
    (last : LastActive b t) (bi : b i ≠ 0) (unit : nodes A i = 1) : w i = w t := by
  obtain ⟨P,_,law⟩ := F.model
  have L1 : (minimumLegendreSix K).eval 1 = 1 := by rw [minimum_legendre_six_eval]; norm_num
  have a := law i bi
  have c := law t last.live
  rw [unit,L1] at a
  rw [F.delayed.terminalUnit,L1] at c
  have nz : P.eval 1 ≠ 0 := by
    intro q
    rw [q,zero_mul,add_zero] at c
    exact one_ne_zero c
  apply mul_left_cancel₀ nz
  exact (add_left_cancel (a.trans c.symm))

#print axioms actual_minimum_aligned_stable_positive_origin_frame
#print axioms minimum_stable_origin_unit_amplitudes

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
