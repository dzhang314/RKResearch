module
public import ERK12QZeroScalarVectorReads
public import ERK12WidthEighteenMinimumQZeroScalarIngress
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open Polynomial WidthEighteen CardinalPair
open scoped BigOperators
noncomputable section

/-- The prior numeric zero is used only through the actual affine
quotient anchor. The exact four sampled cubes rule out that branch. -/
theorem early_numeric_zero_rank_false (Z : Nat→ℝ) (a b : Nat)
    (model : ∀ j < 5,originalLobattoClockD (Z j)=0)
    (pivot : (rankData realOps true Z a b).1≠0)
    (square : (rankData realOps true Z a b).2≠0)
    {P L : ℝ[X]} (actual : MinimumQZeroScalarIngress (Z a) (Z b) P L)
    (zero : L.eval 0=0) : False := by
  let m := constantRow realOps true (Z a) (Z b)
  let d := pivotDet realOps true m
  let K := scaledBasis realOps true m d
  let p := P.coeff
  let k := L.coeff 1
  have dNZ : d≠0 := pivot
  have first : rowDot5 (m 0) p=0 := by
    change rowDot5 (firstRow realOps (Z a)) P.coeff=0
    rw [dot_first_actual actual.degree,actual.firstScalar,mul_zero]
  have cross : rowDot5 (m 1) p=0 := by
    change rowDot5 (crossRow realOps (Z a) (Z b)) P.coeff=0
    rw [dot_cross_actual actual.degree]
    have paid := actual.cross
    dsimp only at paid ⊢
    rw [paid,mul_zero]
  have span (j : Nat) (hj : j < 5) :
      d*p j=p 2*K 0 j+p 3*K 1 j+p 4*K 2 j :=
    scaled_basis_span_early m p first cross j hj
  let v : Fin 3→ℝ := ![p 2,p 3,p 4]
  have nz : v≠0 := by
    intro gone
    have h2 := congrFun gone (0:Fin 3)
    have h3 := congrFun gone (1:Fin 3)
    have h4 := congrFun gone (2:Fin 3)
    norm_num [v] at h2 h3 h4
    apply actual.nonzero
    apply degree_four_zero_of_five_coeffs actual.degree
    intro j hj
    have read := span j hj
    rw [h2,h3,h4] at read
    simp only [zero_mul,add_zero] at read
    exact (mul_eq_zero.mp read).resolve_left dNZ
  have scalar (j : Nat) (hj : j < 5) :
      primitiveX5 realOps p (Z j)=420*(Z j)*(Z j-Z a)*k*eval5 realOps p (Z j) := by
    change primitiveX5 realOps P.coeff (Z j)=420*(Z j)*(Z j-Z a)*k*eval5 realOps P.coeff (Z j)
    rw [primitiveX5_actual_coeffs actual.degree,eval5_actual_coeffs actual.degree,
      actual.firstRead (Z j) (model j hj),degree_one_paid_eval actual.firstFactorDegree,zero,zero_add]
    simp only [k]
    ring
  have vanish (row : Fin 4) : trueSample true Z a K 1 k row.val=0 := by
    unfold trueSample
    apply det3_zero_of_kernel nz
    intro j
    let c := skip a (skip row.val j.val)
    let x := Z c
    let f (i : Nat) := primitiveX5 realOps (K i) x
    let q (i : Nat) := eval5 realOps (K i) x
    have read := scalar c (double_skip_inside a row.val j)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [sample_read_early_explicit,one_mul]
    change (f 0-k*(420*(x*((x-Z a)*q 0))))*p 2+
       ((f 1-k*(420*(x*((x-Z a)*q 1))))*p 3+
       ((f 2-k*(420*(x*((x-Z a)*q 2))))*p 4+0))=0
    calc
      _ = (p 2*f 0+p 3*f 1+p 4*f 2)-
          k*(420*x*(x-Z a))*(p 2*q 0+p 3*q 1+p 4*q 2) := by ring
      _ = 0 := by
        change (p 2*primitiveX5 realOps (K 0) x+p 3*primitiveX5 realOps (K 1) x+
             p 4*primitiveX5 realOps (K 2) x)-
          k*(420*x*(x-Z a))*(p 2*eval5 realOps (K 0) x+p 3*eval5 realOps (K 1) x+
            p 4*eval5 realOps (K 2) x)=0
        rw [←kernel_primitive_three span x,←kernel_eval_three span x]
        change d*primitiveX5 realOps p (Z c)-k*(420*Z c*(Z c-Z a))*(d*eval5 realOps p (Z c))=0
        rw [read]
        ring
  have h := square_test_only_zero true Z a b square vanish
  exact one_ne_zero h.1

#print axioms early_numeric_zero_rank_false

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
