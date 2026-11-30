module
public import ERK12WidthEighteenNewtonRowTransfer
public import ERK12WidthEighteenBoundaryTrace
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

omit [CharZero K] in
theorem row_clockWeightedPower_equals_moment {s : ℕ} (b y v : Fin s→K) (k : ℕ) :
    row (clockWeightedPower b y k) v=clockMoment b y v k := by
  simp only [clockWeightedPower,clockWeightedRow,clockMoment,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A simple reusable transport proof for all actual inherited
weighted moments on the retained cyclic vectors. -/
theorem actual_sharp_retained_cyclic_moment
    (strict : ∀ i j,i≤j→A i j=0)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (support : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0)
    (ell : Fin 18→K) (k j : ℕ)
    (keep : ∀ x,row (clockWeightedPower ell (reflectedClock A) k) (Q.project x)=
                    row (clockWeightedPower ell (reflectedClock A) k) x) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    clockMoment (readPhysical e ell) (readPhysical e (reflectedClock A))
      (η M (readPhysical e v) j) k = clockMoment ell (reflectedClock A) (η A v j) k := by
  dsimp only
  let e := sharpSixEmbed C
  have src : ∀ i∉sliceSlots e,v i=0 := by rw [sharpSixEmbed_exact C];exact support
  have t := Q.tail_paid_scalar strict cut e (sharpSixEmbed_exact C)
    (clockWeightedPower ell (reflectedClock A) k) keep (List.replicate j true) src
  rw [paidStageWord_advances,paidStageWord_advances] at t
  change row (clockWeightedPower (readPhysical e ell) (readPhysical e (reflectedClock A)) k)
    (η (physicalSliceMatrix e Q.reduced) (readPhysical e v) j)=
    row (clockWeightedPower ell (reflectedClock A) k) (η A v j) at t
  simpa only [row_clockWeightedPower_equals_moment] using t

/-- The literal terminal-to-penultimate matrix entry is preserved:
the source basis axis is retained and the target coordinate is
living. No indirect path is substituted for the actual edge. -/
theorem actual_sharp_retained_pen_to_terminal
    (prot : SharpProtectedSuccessors A b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut) :
    physicalSliceMatrix (sharpSixEmbed C) Q.reduced 5 4=A (Fin.last 17) penultimate18 := by
  classical
  let e := sharpSixEmbed C
  obtain ⟨pen,last⟩ := actual_sharp_six_embed_protected prot C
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

/-- The Newton loss budgets pay exactly j+k < 4. The terminal
ordinary successor test is at frequency k+1, while its predecessor
uses k+2; both correspond to precisely the same unary word. -/
theorem actual_sharp_newton_retained_moment_payment
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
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
    have mark := actual_sharp_hMark_back strict ho f6 (k+1) k (by omega) (by omega)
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

#print axioms actual_sharp_retained_cyclic_moment
#print axioms actual_sharp_retained_pen_to_terminal
#print axioms actual_sharp_newton_retained_moment_payment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
