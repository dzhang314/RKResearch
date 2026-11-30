module
public import SDIRKSevenAnchoredLiteralMoments
public import SDIRKSevenPaidFourthModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Physical weighted fourth reads on the original eight-stage tableau -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Reverse SDIRKSix
open Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

def arithFourthSlope (v : K) : K :=
  (-arithAdvanceRead v (1+v)/arithmeticKappa v + arithAdvanceRead v 1)/v

def arithFourthAffine (v x : K) : K :=
  -arithAdvanceRead v 1 + arithFourthSlope v*(x-1)

omit [CharZero K] in
@[simp] lemma arithFourthAffine_one (v : K) :
    arithFourthAffine v 1 = -arithAdvanceRead v 1 := by simp [arithFourthAffine]

omit [CharZero K] in
lemma arithFourthAffine_next (v : K) (hv : v≠0) :
    arithFourthAffine v (1+v) = -arithAdvanceRead v (1+v)/arithmeticKappa v := by
  unfold arithFourthAffine arithFourthSlope
  rw [show 1+v-1=v by ring,div_mul_cancel₀ _ hv]
  ring

omit [CharZero K] in
lemma arithFourthAffine_next_mul (v : K) (hv : v≠0) (hκ : arithmeticKappa v≠0) :
    arithFourthAffine v (1+v)*arithmeticKappa v = -arithAdvanceRead v (1+v) := by
  rw [arithFourthAffine_next v hv,div_mul_cancel₀ _ hκ]

omit [CharZero K] in
private theorem affine_mul_in (v : K) (y w : Fin 8 → K)
    (V : Submodule K (Fin 8 → K)) (hw : w∈V) (hyw : diag y w∈V) :
    (fun i => arithFourthAffine v (y i)*w i)∈V := by
  have e : (fun i => arithFourthAffine v (y i)*w i)=
      (-arithAdvanceRead v 1-arithFourthSlope v) • w+arithFourthSlope v • diag y w := by
    funext i
    simp only [arithFourthAffine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diag_apply]
    ring
  rw [e]
  exact V.add_mem (V.smul_mem _ hw) (V.smul_mem _ hyw)

private theorem arithPhaseCoeffs (v : K) :
    causalCoeffs v (-arithmeticD v) (3*v-2)=arithmeticCoeffs v :=
  A_causal_coeffs v

def actualRearFourth (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) : Fin 8 → K :=
  Op.evalAdj A (Op.N γ⁻¹) (Op.evalAdj A (phaseLift true true γ⁻¹ (rearFirstGap γ A)) b)

def actualFrontFourth (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K :=
  Op.eval A (Op.N γ⁻¹) (Op.eval A (phaseLift false true γ⁻¹ (frontFirstGap γ A)) 1)

/-- Pointwise identification of the original paid rear arithmetic
advance. Only the literal original last two rows are used as detectors.
The explicit κ guard belongs to that two-row affine read, not to order. -/
theorem actual_arithmetic_rear_fourth_vector
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (visible : weightedSeed A b≠0) (tap : rearNearTap γ A b≠0)
    (hκ : arithmeticKappa (rearFirstGap γ A)≠0) (i : Fin 8) :
    let v := rearFirstGap γ A
    let y := literalModelClock true γ⁻¹ A
    let g := literalModelSeed (SDIRKSix.seed A 7)⁻¹ A
    actualRearFourth γ A b i =
      b i*(arithAdvanceRead v (y i)+arithFourthAffine v (y i)*g i) := by
  intro v y g
  let P := actualRearFourth γ A b
  let W := diag b g
  let G := fun j : Fin 8 => b j*arithAdvanceRead v (y j)
  let L := fun j : Fin 8 => arithFourthAffine v (y j)*W j
  let V := annih (treeSpace A 3)
  have g7 := (terminal_seed_formula ho ha hd hγ).1 visible
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have read := actual_rear_local_reads ho ha hd hγ b5
  have cleared : clearsRear 4 P := rear_N_clears_more ha hd hγ
    (actual_rear_lift_clears ho ha hd hγ true ⟨b5,tap⟩)
  have model : P-G∈V := by
    have h := actual_rear_fourth_model ho γ⁻¹ v (-arithmeticD v) (3*v-2)
    rw [arithPhaseCoeffs] at h
    exact h
  have w4 : W∈annih (treeSpace A 4) := by
    have e : W=(SDIRKSix.seed A 7)⁻¹ • weightedSeed A b := by
      funext j
      simp only [W,g,literalModelSeed,diag_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e]
    exact (annih (treeSpace A 4)).smul_mem _ (weightedSeed_paid_four ho)
  have yw : diag y W∈V := by
    have eq : diag y W=γ⁻¹ • diag (reflectedClock A) W := by
      funext j
      simp only [y,literalModelClock,ite_true,diag_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact V.smul_mem _ (reflected_clock_annih_three w4)
  have aff : L∈V := affine_mul_in v y W V
    (annih_antitone (treeSpace_mono A (by decide : 3≤4)) w4) yw
  have y7 : y 7=1 := rear_bank_clock₀ ho ha hd hγ
  have y6 : y 6=1+v := rear_bank_clock₁ ho ha hd hγ
  have w7 : W 7=b 7 := by
    change b 7*((SDIRKSix.seed A 7)⁻¹*SDIRKSix.seed A 7)=b 7
    rw [inv_mul_cancel₀ g7,mul_one]
  have ge : g 6=arithmeticKappa v := by
    exact (rearQuad_eq_literal_seed ho ha hd hγ g7 1).symm.trans read.seed1
  have w6 : W 6=b 6*arithmeticKappa v := by change b 6*g 6=_; rw [ge]
  have zero : P-G-L=0 := by
    apply actual_reflected_last_two_unique ho ha hd hγ (V.sub_mem model aff)
    · change P 7-b 7*arithAdvanceRead v (y 7)-arithFourthAffine v (y 7)*W 7=0
      rw [cleared 7 (by decide),y7,w7,arithFourthAffine_one]
      ring
    · change P 6-b 6*arithAdvanceRead v (y 6)-arithFourthAffine v (y 6)*W 6=0
      have e : arithFourthAffine v (1+v)*(b 6*arithmeticKappa v)=
          b 6*(-arithAdvanceRead v (1+v)) := by
        rw [mul_left_comm,arithFourthAffine_next_mul v read.first_ne hκ]
      rw [cleared 6 (by decide),y6,w6,e]
      ring
  have eq : P i-b i*arithAdvanceRead v (y i)-arithFourthAffine v (y i)*(b i*g i)=0 :=
    congrFun zero i
  change P i=b i*(arithAdvanceRead v (y i)+arithFourthAffine v (y i)*g i)
  linear_combination eq

/-- The actual center read on the original Z/A side. In particular b4=0
is allowed and the conclusion is the weighted read, without cancellation. -/
theorem actual_arithmetic_rear_fourth_read
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (visible : weightedSeed A b≠0) (tap : rearNearTap γ A b≠0)
    (hκ : arithmeticKappa (rearFirstGap γ A)≠0) :
    let v := rearFirstGap γ A
    let y := literalModelClock true γ⁻¹ A 4
    b 4*(arithAdvanceRead v y+arithFourthAffine v y*literalModelSeed (SDIRKSix.seed A 7)⁻¹ A 4)=0 := by
  intro v y
  have g7 := (terminal_seed_formula ho ha hd hγ).1 visible
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have cl : clearsRear 4 (actualRearFourth γ A b) := rear_N_clears_more ha hd hγ
    (actual_rear_lift_clears ho ha hd hγ true ⟨b5,tap⟩)
  have q := actual_arithmetic_rear_fourth_vector ho ha hd hγ visible tap hκ 4
  rw [cl 4 (by decide)] at q
  exact q.symm

/-- The original front arithmetic advance likewise has its literal
affine seed correction, detected on the actual first two stages. -/
theorem actual_arithmetic_front_fourth_vector
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (tap : frontNearTap γ A≠0)
    (hκ : arithmeticKappa (frontFirstGap γ A)≠0) (i : Fin 8) :
    let v := frontFirstGap γ A
    let x := clock γ⁻¹ A
    let g := seed γ⁻¹ A
    actualFrontFourth γ A i = arithAdvanceRead v (x i)+arithFourthAffine v (x i)*g i := by
  intro v x g
  let P := actualFrontFourth γ A
  let G := fun j : Fin 8 => arithAdvanceRead v (x j)
  let L := fun j : Fin 8 => arithFourthAffine v (x j)*g j
  let V := zeroSpace A 3
  have read := actual_front_local_reads ho ha hd hγ
  have cleared : clearsFront 4 P := front_N_clears_more ha hd hγ
    (actual_front_lift_clears ho ha hd hγ true tap)
  have model : P-G∈V := by
    have h := actual_front_fourth_model (A:=A) γ⁻¹ v (-arithmeticD v) (3*v-2)
    rw [arithPhaseCoeffs] at h
    exact h
  have g2 : g∈zeroSpace A 2 := by
    change seed γ⁻¹ A∈_
    rw [seed_scale]
    exact (zeroSpace A 2).smul_mem _ (SDIRKSix.seed_zero A)
  have xg : diag x g∈V := by
    have e : diag x g = γ⁻¹ • diag (nodes A) g := by
      funext j
      simp only [x,clock_scale,diag_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e]
    exact V.smul_mem _ (diag_zeroSpace A 2 g2)
  have aff : L∈V := affine_mul_in v x g V (zeroSpace_mono A (by decide : 2≤3) g2) xg
  have x0 : x 0=1 := front_bank_clock₀ ha hd hγ
  have x1 : x 1=1+v := front_bank_clock₁ ha hd hγ
  have g0 : g 0=1 := read.seed0
  have g1 : g 1=arithmeticKappa v := read.seed1
  have zero : P-G-L=0 := by
    apply SDIRKSeven.cubic_head_unique ho ha hd hγ (V.sub_mem model aff)
    · change P 0-arithAdvanceRead v (x 0)-arithFourthAffine v (x 0)*g 0=0
      rw [cleared 0 (by decide),x0,g0,arithFourthAffine_one]
      ring
    · change P 1-arithAdvanceRead v (x 1)-arithFourthAffine v (x 1)*g 1=0
      rw [cleared 1 (by decide),x1,g1,arithFourthAffine_next_mul v read.first_ne hκ]
      ring
  have eq : P i-arithAdvanceRead v (x i)-arithFourthAffine v (x i)*g i=0 := congrFun zero i
  change P i=arithAdvanceRead v (x i)+arithFourthAffine v (x i)*g i
  linear_combination eq

/-- The A/Z center is supplied by the original forward cut, not by a
claim of ordinary order for any reversed tableau. -/
theorem actual_arithmetic_front_fourth_read
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (tap : frontNearTap γ A≠0)
    (hκ : arithmeticKappa (frontFirstGap γ A)≠0) :
    let v := frontFirstGap γ A
    let x := clock γ⁻¹ A 3
    arithAdvanceRead v x+arithFourthAffine v x*seed γ⁻¹ A 3=0 := by
  intro v x
  have cl : clearsFront 4 (actualFrontFourth γ A) := front_N_clears_more ha hd hγ
    (actual_front_lift_clears ho ha hd hγ true tap)
  have q := actual_arithmetic_front_fourth_vector ho ha hd hγ tap hκ 3
  rw [cl 3 (by decide)] at q
  exact q.symm

omit [CharZero K] in
/-- Bind a weighted fourth read to the true cardinal/seed numerator,
without dividing by the center weight or the nodal derivative. -/
theorem fourth_read_to_cardinals (x g : Fin 8 → K) (p : K[X]) (q : Fin 8)
    (lam E G z : K)
    (hB : b q*cardinalDen x q=uniformMean (K:=K) z (cardinalPoly x q)+lam)
    (hP : p.eval (x q)=(b q*g q)*cardinalDen x q)
    (cut : b q*(E*g q+G)=0) :
    E*p.eval (x q)+G*(uniformMean (K:=K) z (cardinalPoly x q)+lam)=0 := by
  rw [hP,←hB]
  linear_combination (cardinalDen x q)*cut

#print axioms actual_arithmetic_rear_fourth_vector
#print axioms actual_arithmetic_rear_fourth_read
#print axioms actual_arithmetic_front_fourth_vector
#print axioms actual_arithmetic_front_fourth_read
#print axioms fourth_read_to_cardinals

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
