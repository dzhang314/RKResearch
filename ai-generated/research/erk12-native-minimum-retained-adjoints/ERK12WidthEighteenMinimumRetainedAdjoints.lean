module

public import ERK12WidthEighteenMinimumRetainedPaidTrace
public import ERK12WidthEighteenMinimumNewtonAdjoints
public import ERK12WidthEighteenNewtonMomentPayment

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Original aligned-minimum adjoints on a genuinely retained suffix -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem minimum_retained_row_left_scale {s : ℕ} (a : K) (w v : Fin s→K) :
    row (a•w) v=a*row w v := by
  simp only [row_apply,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

private theorem minimum_original_b_weight (j : ℕ) :
    reflectedStageWeight A b j=clockWeightedPower b (reflectedClock A) j := by
  ext i
  simp [reflectedStageWeight,clockWeightedRow,mul_comm]

private theorem minimum_original_h_weight (j : ℕ) :
    reflectedHMark A b j=clockWeightedPower (quadraticSeed A b) (reflectedClock A) j := by
  ext i
  exact reflectedHMark_at i j

theorem actual_minimum_retained_newton_b
    (strict : ∀ i j,i≤j→A i j=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P0 : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (j : ℕ) (positive : 1≤j) (paid : j≤4) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let Y := reflectedClock A
    let h := quadraticSeed A b
    let y := readPhysical e Y
    let w := readPhysical e b
    let g := readPhysical e h
    ∃ P : K[X],P.degree<(j:WithBot ℕ) ∧
      P.eval (Y penultimate18)=(Y penultimate18)^(j-1) ∧
      ((j+1:ℕ):K) • mat A.transpose (clockWeightedPower b Y j)=
        clockWeightedPower b Y (j+1)+clockWeightedPolynomial h Y P ∧
      ((j+1:ℕ):K) • mat M.transpose (clockWeightedPower w y j)=
        clockWeightedPower w y (j+1)+clockWeightedPolynomial g y P := by
  dsimp only
  let Y := reflectedClock A
  let h := quadraticSeed A b
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let a := ((j+1:ℕ):K)
  obtain ⟨P,degree,ori,atPen⟩ := actual_minimum_delayed_newton_b_adjoints strict D P0 j positive paid
  rw [minimum_original_b_weight,minimum_original_b_weight,weightedEval_eq_clockWeightedPolynomial] at ori
  have law : a • mat A.transpose (clockWeightedPower b Y j)=
      clockWeightedPower b Y (j+1)+clockWeightedPolynomial h Y P := ori
  refine ⟨P,degree,atPen,law,?_⟩
  let u := a • clockWeightedPower b Y j
  let w := clockWeightedPower b Y (j+1)+clockWeightedPolynomial h Y P
  have ulit : mat A.transpose u=w := by
    change mat A.transpose (a • clockWeightedPower b Y j)=w
    rw [map_smul]
    exact law
  have keepU (x : Fin 18→K) : row u (Q.project x)=row u x := by
    rw [show u=a • clockWeightedPower b Y j from rfl,minimum_retained_row_left_scale,minimum_retained_row_left_scale]
    rw [Q.preserves_b_weighted_row (fun z=>z^j)]
  have kept := Q.tail_adjoint_identity strict cut e (sharpSixEmbed_exact C) u w keepU
    (sharp_paid_adj_row_target Q u w keepU ulit) ulit
  have readU : readPhysical e u=a•clockWeightedPower (readPhysical e b) (readPhysical e Y) j := rfl
  rw [readU,map_smul] at kept
  exact kept

theorem actual_minimum_retained_newton_h
    (strict : ∀ i j,i≤j→A i j=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P0 : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (k : ℕ) (paid : k≤2) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let Y := reflectedClock A
    let h := quadraticSeed A b
    let y := readPhysical e Y
    let g := readPhysical e h
    ∃ L : K[X], L.degree<((k+2:ℕ):WithBot ℕ) ∧
      L.eval (Y penultimate18)=0 ∧
      mat A.transpose (clockWeightedPower h Y k)=clockWeightedPolynomial h Y L ∧
      mat M.transpose (clockWeightedPower g y k)=clockWeightedPolynomial g y L := by
  dsimp only
  let Y := reflectedClock A
  let h := quadraticSeed A b
  let e := sharpSixEmbed C
  obtain ⟨L,degree,original,pen⟩ := actual_minimum_delayed_newton_h_adjoints strict D P0 k paid
  rw [minimum_original_h_weight,weightedEval_eq_clockWeightedPolynomial] at original
  let u := clockWeightedPower h Y k
  let v := clockWeightedPolynomial h Y L
  have law : mat A.transpose u=v := original
  have keptU (x : Fin 18→K) : row u (Q.project x)=row u x :=
    Q.preserves_h_weighted_row (fun z=>z^k) x
  have kept := Q.tail_adjoint_identity strict cut e (sharpSixEmbed_exact C) u v keptU
    (sharp_paid_adj_row_target Q u v keptU law) law
  exact ⟨L,degree,pen,law,kept⟩

theorem actual_minimum_retained_b_alignment {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    (strict : ∀ i j,i≤j→A i j=0)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let y := readPhysical e (reflectedClock A)
    mat M.transpose (readPhysical e b)=diag y (readPhysical e b) := by
  dsimp only
  let e := sharpSixEmbed C
  let Y := reflectedClock A
  exact Q.tail_adjoint_identity strict cut e (sharpSixEmbed_exact C)
    b (diag Y b) Q.preserves_b_row
    (sharp_paid_adj_row_target Q b (diag Y b) Q.preserves_b_row prot.alignment)
    prot.alignment

theorem actual_minimum_retained_pen_to_terminal
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) :
    physicalSliceMatrix (sharpSixEmbed C) Q.reduced 5 4=A (Fin.last 17) penultimate18 := by
  classical
  let e := sharpSixEmbed C
  obtain ⟨pen,last⟩ := minimum_retained_six_embed_protected prot C
  change LinearMap.toMatrix' Q.reduced (e 5) (e 4)=_
  rw [last,pen,LinearMap.toMatrix'_apply]
  let u : Fin 18→K := Pi.single penultimate18 1
  change Q.project (mat A (Q.project u)) (Fin.last 17)=_
  have kept : penultimate18∈Q.kept := Q.living_kept prot.penLive
  have fix : Q.project u=u := Q.fixed _ (fun i off=>by
    have ne : i≠penultimate18 := fun eq=>off (eq.symm ▸ kept)
    simp [u,ne])
  rw [fix]
  have same := congrFun (Q.weight (mat A u)) (Fin.last 17)
  rw [diag_apply,diag_apply] at same
  rw [mul_left_cancel₀ prot.lastLive same]
  change (∑ i,A (Fin.last 17) i*u i)=_
  rw [Finset.sum_eq_single penultimate18]
  · simp [u]
  · intro j _ ne
    simp [u,ne]
  · simp

theorem minimum_delayed_h_mark_mem {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    (n k : ℕ) (rn : n ≤ 4) (kn : k < n) :
    reflectedHMark A b k ∈ back A b n := by
  rw [D.hBand n rn]
  exact mem_weightedBand.mpr ⟨X^k,
     (degree_X_pow_le k).trans_lt (WithBot.coe_lt_coe.mpr kn),by
       funext i
       rw [weightedEval_apply,eval_pow,eval_X,reflectedHMark_at]⟩

theorem actual_minimum_retained_newton_moment_payment
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (grade : v∈treeSpace A 6)
    (support : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let b' := readPhysical e b
    let h := readPhysical e (quadraticSeed A b)
    let y := readPhysical e (reflectedClock A)
    let w := readPhysical e v
    (∀ j k,j+k<4 → clockMoment h y (η M w j) k=0) ∧
    (∀ j k,j+k<4 → clockMoment b' y (η M w j) (k+2)=
      ((k+2:ℕ):K)*clockMoment b' y (η M w (j+1)) (k+1)) := by
  dsimp only
  let Y := reflectedClock A
  let h := quadraticSeed A b
  constructor
  · intro j k paid
    rw [actual_sharp_retained_cyclic_moment strict Q C support h k j
      (Q.preserves_h_weighted_row (fun z=>z^k))]
    rw [←sharp_h_mark_eq_clockMoment]
    have mark := minimum_delayed_h_mark_mem D (k+1) k (by omega) (by omega)
    exact mem_annih.mp (back_annih ho (6+j) (k+1) (by omega) mark) _
      (pow_mem_tree 6 j grade)
  · intro j k paid
    rw [actual_sharp_retained_cyclic_moment strict Q C support b (k+2) j
      (Q.preserves_b_weighted_row (fun z=>z^(k+2))),
      actual_sharp_retained_cyclic_moment strict Q C support b (k+1) (j+1)
      (Q.preserves_b_weighted_row (fun z=>z^(k+1))),
      native_clockMoment ho (pow_mem_tree 6 j grade) (by omega),
      native_clockMoment ho (pow_mem_tree 6 (j+1) grade) (by omega),
      tap_then_pow,tap_then_pow,show k+1+(j+1)=k+2+j by omega,
      Nat.factorial_succ (k+1),Nat.cast_mul,mul_assoc]

theorem actual_minimum_retained_quadratic_adjoint
    (strict : ∀ i j,i≤j→A i j=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P0 : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let y := readPhysical e (reflectedClock A)
    let b' := readPhysical e b
    let h := readPhysical e (quadraticSeed A b)
    (2:K) • mat M.transpose (fun i=>y i*b' i)=(fun i=>y i^2*b' i)+h := by
  dsimp only
  obtain ⟨P,deg,pen,_,law⟩ :=
    actual_minimum_retained_newton_b strict D P0 Q C 1 (by decide) (by decide)
  let x := reflectedClock A penultimate18
  have eq : P=1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ({x}:Finset K)
    · rw [Finset.card_singleton]
      exact (degree_sub_le P 1).trans_lt (max_lt_iff.mpr ⟨deg,by simp⟩)
    · intro z hz
      rw [Finset.mem_singleton.mp hz,eval_sub,eval_one]
      have e : P.eval x=1 := by
        change P.eval x=x^0 at pen
        rwa [pow_zero] at pen
      rw [e,sub_self]
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let y := readPhysical e (reflectedClock A)
  let wb := readPhysical e b
  let h := readPhysical e (quadraticSeed A b)
  change (2:K)•mat M.transpose (clockWeightedPower wb y 1)=
    clockWeightedPower wb y 2+clockWeightedPolynomial h y P at law
  rw [eq] at law
  have bPow : clockWeightedPower wb y 1=(fun i=>y i*wb i) := by
    ext i
    simp only [clockWeightedPower,clockWeightedRow,pow_one]
  rw [bPow] at law
  refine law.trans ?_
  ext i
  simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,Pi.add_apply,eval_one,one_mul] <;> rfl

#print axioms actual_minimum_retained_newton_b
#print axioms actual_minimum_retained_newton_h
#print axioms actual_minimum_retained_b_alignment
#print axioms actual_minimum_retained_pen_to_terminal
#print axioms minimum_delayed_h_mark_mem
#print axioms actual_minimum_retained_newton_moment_payment
#print axioms actual_minimum_retained_quadratic_adjoint

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
