module
public import ERK12WidthEighteenNewtonOriginalRows
public import ERK12PaidAdjointSlice
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev clockWeightedPower {s : ℕ} (b y : Fin s→K) (n : ℕ) : Fin s→K :=
  clockWeightedRow b y fun z=>z^n

abbrev clockWeightedPolynomial {s : ℕ} (b y : Fin s→K) (P : K[X]) : Fin s→K :=
  clockWeightedRow b y P.eval

omit [CharZero K] in
theorem weightedEval_eq_clockWeightedPolynomial {s : ℕ} (b y : Fin s→K) (P : K[X]) :
    weightedEval y b P=clockWeightedPolynomial b y P := by
  ext i
  simp only [weightedEval_apply,clockWeightedPolynomial,clockWeightedRow]

private theorem row_left_scale_nat {s : ℕ} (a : K) (w v : Fin s→K) :
    row (a•w) v=a*row w v := by
  simp only [row_apply,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

private theorem sharp_b_weight_literal (j : ℕ) :
    reflectedStageWeight A b j=clockWeightedPower b (reflectedClock A) j := by
  ext i
  simp [reflectedStageWeight,clockWeightedRow,mul_comm]

private theorem sharp_h_weight_literal (j : ℕ) :
    reflectedHMark A b j=clockWeightedPower (quadraticSeed A b) (reflectedClock A) j := by
  ext i
  exact reflectedHMark_at i j

/-- The target of an actual stable adjoint law is automatically
preserved if the input row is preserved. No case-specific claim
about rooted products on the shortened slice is required. -/
theorem sharp_paid_adj_row_target
    (Q : SharpPaidRetraction A b) (u w : Fin 18→K)
    (keep : ∀ v,row u (Q.project v)=row u v)
    (law : mat A.transpose u=w) (v : Fin 18→K) :
    row w (Q.project v)=row w v := by
  rw [←law,row_mat_transpose,row_mat_transpose]
  calc
    _ = row u (Q.project (mat A (Q.project v))) := (keep _).symm
    _ = row u (Q.project (mat A v)) := by rw [Q.advance]
    _ = _ := keep _

/-- Same denominator-cleared b-primitive law, with the same original
bounded-degree P, before and after physical restriction. -/
theorem actual_sharp_restrict_newton_b
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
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
  obtain ⟨P,degree,ori,atPen⟩ := actual_sharp_newton_b_adjoints strict ho f6 j positive paid
  rw [sharp_b_weight_literal,sharp_b_weight_literal,weightedEval_eq_clockWeightedPolynomial] at ori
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
    rw [show u=a • clockWeightedPower b Y j from rfl,row_left_scale_nat,row_left_scale_nat]
    rw [Q.preserves_b_weighted_row (fun z=>z^j)]
  have kept := Q.tail_adjoint_identity strict cut e (sharpSixEmbed_exact C) u w keepU
    (sharp_paid_adj_row_target Q u w keepU ulit) ulit
  have readU : readPhysical e u=a•clockWeightedPower (readPhysical e b) (readPhysical e Y) j := rfl
  rw [readU,map_smul] at kept
  exact kept

/-- The same actual h-polynomial row and divisor root before and
after restriction. In particular the h row is not inferred from
slice row sums or from ordinary adjoints of the shortened tableau. -/
theorem actual_sharp_restrict_newton_h
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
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
  obtain ⟨L,degree,original,pen⟩ := actual_sharp_newton_h_adjoints strict ho f6 k paid
  rw [sharp_h_weight_literal,weightedEval_eq_clockWeightedPolynomial] at original
  let u := clockWeightedPower h Y k
  let v := clockWeightedPolynomial h Y L
  have law : mat A.transpose u=v := original
  have keptU (x : Fin 18→K) : row u (Q.project x)=row u x :=
    Q.preserves_h_weighted_row (fun z=>z^k) x
  have kept := Q.tail_adjoint_identity strict cut e (sharpSixEmbed_exact C) u v keptU
    (sharp_paid_adj_row_target Q u v keptU law) law
  exact ⟨L,degree,pen,law,kept⟩

#print axioms sharp_paid_adj_row_target
#print axioms actual_sharp_restrict_newton_b
#print axioms actual_sharp_restrict_newton_h

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
