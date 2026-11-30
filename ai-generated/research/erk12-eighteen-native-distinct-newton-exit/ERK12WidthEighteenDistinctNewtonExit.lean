module
public import ERK12WidthEighteenActualNewtonTop
public import ERK12WidthEighteenDistinctPenultimate
public import ERK12WidthEighteenNoLocalizedTail
public import ERK12RawDistinctCorrection
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev linearShadowCorrection (t : K) (P L : K[X]) : K[X] :=
  (3:K)•L+t•P-X^2

private theorem linear_shadow_correction_degree (t : K) {P L : K[X]}
    (p : P.degree<(2:WithBot ℕ)) (l : L.degree<(3:WithBot ℕ)) :
    (linearShadowCorrection t P L).degree<(3:WithBot ℕ) := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt_iff.mpr
  constructor
  · apply (degree_add_le _ _).trans_lt
    exact max_lt_iff.mpr ⟨(degree_smul_le _ _).trans_lt l,
      (degree_smul_le _ _).trans_lt (p.trans (by decide))⟩
  · exact (degree_X_pow_le 2).trans_lt (by decide)

/-- Combine the actual hY and bY² primitive laws on the same
shadow, without separately identifying either multiplier. -/
theorem linear_shadow_correction_eq {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b y h : Fin s→K} (t : K) {P L : K[X]}
    (b2 : (3:K) • mat A.transpose (clockWeightedPower b y 2)=
      clockWeightedPower b y 3+clockWeightedPolynomial h y P)
    (h1 : mat A.transpose (clockWeightedPower h y 1)=clockWeightedPolynomial h y L) :
    (3:K) • mat A.transpose (diag y (linearNewtonShadow b y h t))=
      diag y (diag y (linearNewtonShadow b y h t))+
        clockWeightedPolynomial h y (linearShadowCorrection t P L) := by
  have read : diag y (linearNewtonShadow b y h t)=
      clockWeightedPower h y 1+t•clockWeightedPower b y 2 := by
    ext i
    simp only [diag_apply,linearNewtonShadow,clockWeightedPower,clockWeightedRow,
      pow_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [read,map_add,map_smul,smul_add,smul_comm (3:K) t,b2,h1]
  ext i
  simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,diag_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,linearShadowCorrection,eval_sub,eval_add,eval_smul,
    eval_pow,eval_X,pow_one]
  ring

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem actual_sharp_retained_b_alignment (prot : SharpProtectedSuccessors A b)
    (strict : ∀ i j,i≤j→A i j=0)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let y := readPhysical e (reflectedClock A)
    mat M.transpose (readPhysical e b)=diag y (readPhysical e b) := by
  dsimp only
  let e := sharpSixEmbed C
  let Y := reflectedClock A
  have eq := Q.tail_adjoint_identity strict cut e (sharpSixEmbed_exact C)
    b (diag Y b) Q.preserves_b_row
    (sharp_paid_adj_row_target Q b (diag Y b) Q.preserves_b_row prot.alignment)
    prot.alignment
  exact eq

/-- Original strict width eighteen, ordinary order twelve, f6=7:
a genuine retained six-slot suffix with five distinct active
exterior h-sites is impossible. The shortened advance is only
used as a literal paid linear restriction. -/
theorem actual_sharp_distinct_active_retained_newton_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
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
  have prot := actual_sharp_protected_successors_native strict ho f6
  obtain ⟨ep,et⟩ := actual_sharp_six_embed_protected prot C
  have extActive (i : Fin 6) (hi : (i : ℕ) < 5) : h i≠0 :=
    active (e i) (sharpSixEmbed_exterior prot Q C hi)
  have extDistinct (i j : Fin 6) (hi : (i : ℕ) < 5) (hj : (j : ℕ) < 5) (same : y i=y j) : i=j :=
    e.injective (distinct (sharpSixEmbed_exterior prot Q C hi)
      (sharpSixEmbed_exterior prot Q C hj) same)
  have gap : y 1≠y 2 := fun eq=>(by decide : (1:Fin 6)≠2)
    (extDistinct 1 2 (by decide) (by decide) eq)
  have ht : h 5=0 := by change H (e 5)=0;rw [et];exact prot.lastH
  have yt : y 5=0 := by
    change Y (e 5)=0
    rw [et]
    change (1:K)-nodes A (Fin.last 17)=0
    rw [prot.lastUnit,sub_self]
  have pH : h 4=-(wb 4*y 4^2) := by
    change H (e 4)=-(b (e 4)*Y (e 4)^2)
    rw [ep]
    exact prot.penH
  have clock : y 4=t := by change Y (e 4)=t;rw [ep]
  have tn : t≠0 := fun zero=>prot.penOffUnit (sub_eq_zero.mp zero).symm
  obtain ⟨v,grade,live,support⟩ := actual_sharp_newton_nonzero_exterior_seed strict ho f6 C
  have full : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0 :=
    fun i off=>support i (fun e=>off (Finset.mem_erase.mp e).2)
  have top := actual_sharp_newton_top_of_exterior strict ho f6 Q C active distinct grade live support
  obtain ⟨four,three⟩ := actual_sharp_distinct_tail_third_fourth_zero strict ho f6 Q C gap grade full top
  let w := readPhysical e v
  have paid : ProtectedSixPaidTrace M wb y h w ∧ ∀ k,tap M wb k w=tap A b k v :=
    actual_sharp_six_paid_trace strict ho f6 Q C grade full
  obtain ⟨trace,agree⟩ := paid
  have silent := raw_distinct_three_donor_shadow_zero (A:=M) (b:=wb) (y:=y) (h:=h) (v:=w)
    trace.strict (by rwa [agree]) (by rwa [agree]) (by rwa [agree]) ht yt pH
    (actual_sharp_retained_b_alignment prot strict Q C) trace.hEarly
  rw [clock] at silent
  obtain ⟨P,dp,_,pOld,pNew⟩ := actual_sharp_restrict_newton_b strict ho f6 Q C 2 (by decide) (by decide)
  obtain ⟨L,dl,_,lOld,lNew⟩ := actual_sharp_restrict_newton_h strict ho f6 Q C 1 (by decide)
  let R := linearShadowCorrection t P L
  have dR : R.degree<(3:WithBot ℕ) := linear_shadow_correction_degree t dp dl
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
  have hMoment : (∑ i,Y i*H i)=0 := by
    have test := actual_sharp_hY_payment strict ho f6 0 (by decide) (one_mem_treeSpace A 0)
    simp only [row_apply,dotProduct,diag_apply,Pi.one_apply,mul_one] at test
    simpa only [Y,H,mul_comm] using test
  have bMoment : (∑ i,Y i^2*b i)≠0 := by
    have pay := reflected_power_mass ho 2 (by decide)
    intro zeroMass
    have equ : reflectedProbe A b 0 2 1=∑ i,Y i^2*b i := by
      simp only [reflectedProbe,row_apply,dotProduct,Pi.one_apply,mul_one,pow_zero,one_mul,Y,mul_comm]
    rw [equ,zeroMass,mul_zero] at pay
    exact one_ne_zero pay.symm
  exact original_linear_shadow_exclusion strict b Y H t tn origLaw hMoment bMoment

/-- Fully native actual elimination of either stated sharp
no-spill or all-distinct-living-clock guard. This is not a
statement about the remaining sharp spill branch or all width 18. -/
theorem actual_sharp_noSpill_or_distinct_excluded
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b) :
    False := by
  obtain ⟨Q,_,cut,sat,_,active,distinct⟩ := actual_sharp_distinct_active_paid_tail strict ho f6 conditions
  exact actual_sharp_distinct_active_retained_newton_false strict ho f6 Q sat.physical active distinct

#print axioms actual_sharp_distinct_active_retained_newton_false
#print axioms actual_sharp_noSpill_or_distinct_excluded

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
