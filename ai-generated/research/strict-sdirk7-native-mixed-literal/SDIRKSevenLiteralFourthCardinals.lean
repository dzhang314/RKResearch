module
public import SDIRKSevenLiteralFourthRead
public import SDIRKSevenDistinctKappa
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual HasOrder-to-weighted-cardinal seam in both scalar orientations -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

omit [CharZero K] in
theorem literal_scaled_seed_eq (z : K) :
    seed z A=literalModelSeed (z^2) A := by
  rw [seed_scale]
  rfl

omit [CharZero K] in
/-- In Z/A the canonical seed is normalized at the original front.
This factor binds the entire rear bank, not only the middle probe. -/
theorem literal_seed_ratio_ZA (z : K) (g7 : SDIRKSix.seed A 7≠0) (i : Fin 8) :
    (z^2*SDIRKSix.seed A 7)*literalModelSeed (SDIRKSix.seed A 7)⁻¹ A i =
      literalModelSeed (z^2) A i := by
  unfold literalModelSeed
  calc
    _ = z^2*((SDIRKSix.seed A 7)*(SDIRKSix.seed A 7)⁻¹)*SDIRKSix.seed A i := by ring
    _ = _ := by rw [mul_inv_cancel₀ g7,mul_one]

omit [CharZero K] in
/-- In A/Z the canonical normalization is at the original terminal
seed. It rescales the entire original forward arithmetic bank. -/
theorem literal_seed_ratio_AZ (hγ : γ≠0) (i : Fin 8) :
    ((SDIRKSix.seed A 7)⁻¹*γ^2)*seed γ⁻¹ A i =
      literalModelSeed (SDIRKSix.seed A 7)⁻¹ A i := by
  rw [literal_scaled_seed_eq]
  unfold literalModelSeed
  calc
    _ = (SDIRKSix.seed A 7)⁻¹*(γ*γ⁻¹)^2*SDIRKSix.seed A i := by ring
    _ = _ := by rw [mul_inv_cancel₀ hγ,one_pow,mul_one]

/-- Z/A uses the original moments and the original weighted rear advance.
The actual cardinal model knows its arithmetic-endpoint seed scale.
Distinctness concerns only actual labels, and neither b4 nor ℓ at b4
is canceled. No exceptional-stride premise is needed for this leaf. -/
theorem actual_ZA_cardinal_fourth
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (tap : rearNearTap γ A b≠0)
    (distinct : Function.Injective (literalModelClock false γ⁻¹ A)) :
    let z := γ⁻¹
    let x := literalModelClock false z A
    let g := literalModelSeed (z^2) A
    let v := rearFirstGap γ A
    let y := literalModelClock true z A 4
    let σ := z^2*SDIRKSix.seed A 7
    σ≠0 ∧ ∃ lam : K, ∃ p : K[X], p.degree<3 ∧
      (∀ i, b i*cardinalDen x i=uniformMean z (cardinalPoly x i)+lam) ∧
      (∀ i, p.eval (x i)=(b i*g i)*cardinalDen x i) ∧
      arithFourthAffine v y*p.eval (x 4)+σ*arithAdvanceRead v y*
        (uniformMean z (cardinalPoly x 4)+lam)=0 := by
  intro z x g v y σ
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have s0 : σ≠0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hγ)) g7
  have nodeDistinct := distinct_nodes_of_literalClock false γ⁻¹ distinct
  have kk := actual_rear_kappa_nonzero_of_distinct ho ha hd hγ nodeDistinct
  obtain ⟨lam,p,pOrd,weight,seed⟩ := actual_literal_cardinal_moments ho false z (z^2) distinct
  have raw := actual_arithmetic_rear_fourth_read ho ha hd hγ vis tap kk
  change b 4*(arithAdvanceRead v y+
    arithFourthAffine v y*literalModelSeed (SDIRKSix.seed A 7)⁻¹ A 4)=0 at raw
  have norm : σ*literalModelSeed (SDIRKSix.seed A 7)⁻¹ A 4=g 4 :=
    literal_seed_ratio_ZA z g7 4
  have paid : b 4*(arithFourthAffine v y*g 4+σ*arithAdvanceRead v y)=0 := by
    rw [← norm]
    linear_combination σ*raw
  exact ⟨s0,lam,p,pOrd,weight,seed, fourth_read_to_cardinals x g p 4 lam
    (arithFourthAffine v y) (σ*arithAdvanceRead v y) z (weight 4) (seed 4) paid⟩

/-- A/Z only reflects original scalar clocks. The canonical center is
the original stage 3, and the arithmetic side uses its original forward
advance. No reversed-ordinary-order premise or weight division occurs. -/
theorem actual_AZ_cardinal_fourth
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (tap : frontNearTap γ A≠0)
    (distinct : Function.Injective (literalModelClock true γ⁻¹ A)) :
    let z := γ⁻¹
    let x := literalModelClock true z A
    let g := literalModelSeed (SDIRKSix.seed A 7)⁻¹ A
    let v := frontFirstGap γ A
    let y := clock z A 3
    let σ := (SDIRKSix.seed A 7)⁻¹*γ^2
    σ≠0 ∧ ∃ lam : K, ∃ p : K[X], p.degree<3 ∧
      (∀ i, b i*cardinalDen x i=uniformMean z (cardinalPoly x i)+lam) ∧
      (∀ i, p.eval (x i)=(b i*g i)*cardinalDen x i) ∧
      arithFourthAffine v y*p.eval (x 3)+σ*arithAdvanceRead v y*
        (uniformMean z (cardinalPoly x 3)+lam)=0 := by
  intro z x g v y σ
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have s0 : σ≠0 := mul_ne_zero (inv_ne_zero g7) (pow_ne_zero 2 hγ)
  have nodeDistinct := distinct_nodes_of_literalClock true γ⁻¹ distinct
  have kk := actual_front_kappa_nonzero_of_distinct ho ha hd hγ vis nodeDistinct
  obtain ⟨lam,p,pOrd,weight,seedRead⟩ :=
    actual_literal_cardinal_moments ho true z (SDIRKSix.seed A 7)⁻¹ distinct
  have raw := actual_arithmetic_front_fourth_read ho ha hd hγ tap kk
  change arithAdvanceRead v y+arithFourthAffine v y*seed z A 3=0 at raw
  have norm : σ*seed z A 3=g 3 := literal_seed_ratio_AZ hγ 3
  have paid : b 3*(arithFourthAffine v y*g 3+σ*arithAdvanceRead v y)=0 := by
    rw [← norm]
    linear_combination (b 3*σ)*raw
  exact ⟨s0,lam,p,pOrd,weight,seedRead, fourth_read_to_cardinals x g p 3 lam
    (arithFourthAffine v y) (σ*arithAdvanceRead v y) z (weight 3) (seedRead 3) paid⟩

/-- The normalized affine cubic cancels on the three true rear arithmetic
sites, using their proven live weights and no polynomial-factor shortcut. -/
theorem actual_rear_arithmetic_fourth_bank_zero
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (tap : rearNearTap γ A b≠0)
    (hκ : arithmeticKappa (rearFirstGap γ A)≠0) (i : Fin 3) :
    let v := rearFirstGap γ A
    let y := literalModelClock true γ⁻¹ A (rearStage i)
    arithAdvanceRead v y+arithFourthAffine v y*(arithmeticH v y/arithmeticH v 1)=0 := by
  intro v y
  obtain ⟨_,_,g7,h⟩ := actual_literal_arithmetic_rear ho ha hd hγ vis tap
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  obtain ⟨b7,b6,_,_,_⟩ := terminal_chronology ho ha hd hγ
  have live : b (rearStage i)≠0 := by
    fin_cases i
    exacts [b7,b6,b5]
  have cl : clearsRear 4 (actualRearFourth γ A b) := rear_N_clears_more ha hd hγ
    (actual_rear_lift_clears ho ha hd hγ true ⟨b5,tap⟩)
  have q := actual_arithmetic_rear_fourth_vector ho ha hd hγ vis tap hκ (rearStage i)
  have hi : 4≤(rearStage i).val := by fin_cases i <;> decide
  rw [cl _ hi] at q
  have zero := (mul_eq_zero.mp q.symm).resolve_left live
  rw [(h i).2] at zero
  exact zero

/-- The same cancellation at the actual front arithmetic bank, with
no weights used and no reversed tableau. -/
theorem actual_front_arithmetic_fourth_bank_zero
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (tap : frontNearTap γ A≠0)
    (hκ : arithmeticKappa (frontFirstGap γ A)≠0) (i : Fin 3) :
    let v := frontFirstGap γ A
    let y := clock γ⁻¹ A (frontStage i)
    arithAdvanceRead v y+arithFourthAffine v y*(arithmeticH v y/arithmeticH v 1)=0 := by
  intro v y
  obtain ⟨_,_,h⟩ := actual_literal_arithmetic_front ho ha hd hγ tap
  have cl : clearsFront 4 (actualFrontFourth γ A) := front_N_clears_more ha hd hγ
    (actual_front_lift_clears ho ha hd hγ true tap)
  have q := actual_arithmetic_front_fourth_vector ho ha hd hγ tap hκ (frontStage i)
  have hi : (frontStage i).val<4 := by fin_cases i <;> decide
  change actualFrontFourth γ A (frontStage i)=
    arithAdvanceRead v y+arithFourthAffine v y*seed γ⁻¹ A (frontStage i) at q
  have prof : seed γ⁻¹ A (frontStage i)=arithmeticH v y/arithmeticH v 1 := by
    simpa only [literalModelClock_front] using (h i).2
  rw [cl _ hi,prof] at q
  exact q.symm

#print axioms literal_seed_ratio_ZA
#print axioms literal_seed_ratio_AZ
#print axioms actual_ZA_cardinal_fourth
#print axioms actual_AZ_cardinal_fourth
#print axioms actual_rear_arithmetic_fourth_bank_zero
#print axioms actual_front_arithmetic_fourth_bank_zero

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
