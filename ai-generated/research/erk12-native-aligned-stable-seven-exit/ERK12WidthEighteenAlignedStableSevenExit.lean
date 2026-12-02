module
public import ERK12WidthEighteenMinimumRetainedNewtonTop
public import ERK12WidthEighteenMinimumRetainedWedge
public import ERK12WidthEighteenAlignedStableSevenRetainedGeometry
public import ERK12WidthEighteenDistinctNewtonExit
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem minimum_retained_linear_shadow_correction_degree (t : K) {P L : K[X]}
    (p : P.degree<(2:WithBot ℕ)) (l : L.degree<(3:WithBot ℕ)) :
    (linearShadowCorrection t P L).degree<(3:WithBot ℕ) := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt_iff.mpr
  constructor
  · apply (degree_add_le _ _).trans_lt
    exact max_lt_iff.mpr ⟨(degree_smul_le _ _).trans_lt l,
      (degree_smul_le _ _).trans_lt (p.trans (by decide))⟩
  · exact (degree_X_pow_le 2).trans_lt (by decide)

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Original strict width eighteen, ordinary order twelve,
minimum sextic rank: a true pure-quintic-paid retained six-slot
suffix with five distinct active exterior h-sites and an original
terminal-reading E6 dual is impossible. The shorter operator is
only a paid linear restriction, not a claimed RK tableau. -/
theorem actual_minimum_retained_distinct_active_newton_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t₀ : Fin 18} (D : MinimumAlignedDelayed A b t₀) (prot : MinimumProtectedAligned A b t₀)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (ker : StableSevenRetractionKernel Q)
    {ρ : Fin 18→K} (dual : ρ∈annih (treeSpace A 6)) (live : ρ t₀≠0)
    (active : ∀ i∈sharpRetainedExterior Q cut,quadraticSeed A b i≠0)
    (distinct : Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18))) :
    False := by
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let Y := reflectedClock A
  let H := quadraticSeed A b
  let y := readPhysical e Y
  let h := readPhysical e H
  let wb := readPhysical e b
  let t := Y penultimate18
  obtain ⟨ep,et⟩ := minimum_retained_six_embed_protected prot C
  have extActive (i : Fin 6) (hi : (i : ℕ) < 5) : h i≠0 :=
    active (e i) (minimum_retained_six_embed_exterior prot Q C hi)
  have extDistinct (i j : Fin 6) (hi : (i : ℕ) < 5) (hj : (j : ℕ) < 5) (same : y i=y j) : i=j :=
    e.injective (distinct (minimum_retained_six_embed_exterior prot Q C hi)
      (minimum_retained_six_embed_exterior prot Q C hj) same)
  have gap : y 1≠y 2 := fun eq=>(by decide : (1:Fin 6)≠2)
    (extDistinct 1 2 (by decide) (by decide) eq)
  have ht : h 5=0 := by change H (e 5)=0;rw [et];exact prot.terminalH
  have yt : y 5=0 := by
    change Y (e 5)=0
    rw [et]
    exact prot.terminal
  have pH : h 4=-(wb 4*y 4^2) := by
    change H (e 4)=-(b (e 4)*Y (e 4)^2)
    rw [ep]
    exact prot.penH
  have clock : y 4=t := by change Y (e 4)=t;rw [ep]
  have tn : t≠0 := prot.penOffUnit
  obtain ⟨v,grade,full,seen⟩ := actual_minimum_retained_six_has_exterior_seed
    strict ho f6 prot Q C dual live
  have top := actual_minimum_retained_newton_top_of_exterior_read
    strict ho D prot Q C active distinct grade full seen
  obtain ⟨four,three⟩ := actual_minimum_retained_distinct_tail_third_fourth_zero
    strict ho prot Q C ker gap grade full top
  let w := readPhysical e v
  have paid : ProtectedSixPaidTrace M wb y h w ∧ ∀ k,tap M wb k w=tap A b k v :=
    actual_minimum_retained_six_paid_trace strict ho prot Q C grade full
  obtain ⟨trace,agree⟩ := paid
  have silent := raw_distinct_three_donor_shadow_zero (A:=M) (b:=wb) (y:=y) (h:=h) (v:=w)
    trace.strict (by rwa [agree]) (by rwa [agree]) (by rwa [agree]) ht yt pH
    (actual_minimum_retained_b_alignment prot strict Q C) trace.hEarly
  rw [clock] at silent
  obtain ⟨P,dp,_,pOld,pNew⟩ := actual_minimum_retained_newton_b strict D prot Q C 2 (by decide) (by decide)
  obtain ⟨L,dl,_,lOld,lNew⟩ := actual_minimum_retained_newton_h strict D prot Q C 1 (by decide)
  let R := linearShadowCorrection t P L
  have dR : R.degree<(3:WithBot ℕ) := minimum_retained_linear_shadow_correction_degree t dp dl
  have rawLaw := linear_shadow_correction_eq (A:=M) (b:=wb) (y:=y) (h:=h) t pNew lNew
  have origLaw := linear_shadow_correction_eq (A:=A) (b:=b) (y:=Y) (h:=H) t pOld lOld
  have zero := raw_retained_linear_shadow_correction_zero trace.strict extActive extDistinct
    silent R dR rawLaw
  change (3:K)•mat A.transpose (diag Y (linearNewtonShadow b Y H t))=
    diag Y (diag Y (linearNewtonShadow b Y H t))+clockWeightedPolynomial H Y R at origLaw
  rw [zero] at origLaw
  have clear : clockWeightedPolynomial H Y (0:K[X])=0 := by
    ext i
    simp only [clockWeightedPolynomial,clockWeightedRow,eval_zero,zero_mul,Pi.zero_apply]
  rw [clear,add_zero] at origLaw
  exact original_linear_shadow_exclusion strict b Y H t tn origLaw
    (actual_minimum_original_hY_moment ho D)
    (actual_original_reflected_power_sum_nonzero ho 2 (by decide))

/-- The aligned, stable, minimum sextic chart cannot have seven
zero output weights in its **original** strict order-twelve tableau. -/
theorem actual_minimum_aligned_stable_seven_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (first : firstSeed A b=0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card=7) : False := by
  obtain ⟨t,last⟩ := exists_lastActive ho (by decide)
  obtain ⟨_,D,_,_⟩ :=
    actual_minimum_aligned_stable_seven_raw_marks strict ho f6 last first same seven
  have prot := actual_minimum_protected_aligned strict ho last D
  obtain ⟨Q,ker,cut,sat⟩ :=
    actual_minimum_aligned_stable_seven_saturated_retraction strict ho f6 last first same seven
  obtain ⟨active,distinct⟩ :=
    actual_minimum_aligned_stable_seven_active_distinct_retained strict ho f6 last first same seven Q sat
  obtain ⟨q,q5,qt,_⟩ :=
    actual_minimum_aligned_stable_seven_terminal_split strict ho f6 last first same seven
  have dual : diag b q∈annih (treeSpace A 6) :=
    paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem q5)
  exact actual_minimum_retained_distinct_active_newton_false strict ho f6 D prot Q sat.physical
    ker dual (mul_ne_zero last.live qt) active distinct

/-- An actual aligned stable minimum order-twelve tableau, if any,
has at most six original physical zero weights, origin included. The
remaining stable lower-count charts are not claimed impossible. -/
theorem actual_minimum_aligned_stable_at_most_six_zeros
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (first : firstSeed A b=0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b) :
    (physicalZeroSites b).card≤6 := by
  have most := (actual_minimum_stable_raw_high_census strict ho f6 same).1
  by_contra! over
  exact actual_minimum_aligned_stable_seven_false strict ho f6 first same (by omega)

#print axioms actual_minimum_retained_distinct_active_newton_false
#print axioms actual_minimum_aligned_stable_seven_false
#print axioms actual_minimum_aligned_stable_at_most_six_zeros

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
