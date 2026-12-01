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

/-- The separately paid constant-head contact gives a
two-coordinate kernel. No value is imputed at a foreign zero,
and the literal second cross stays the same. -/
theorem no_early_numeric_zero_rank_false (Z : Nat→ℝ) (a b : Nat)
    (model : ∀ j < 5,originalLobattoClockD (Z j)=0)
    (pivot : (rankData realOps false Z a b).1≠0)
    (square : (rankData realOps false Z a b).2≠0)
    {P L : ℝ[X]} (actual : MinimumQZeroScalarIngress (Z a) (Z b) P L)
    (anchored : (primitive (P+C (P.eval 0)*fixedLobattoFive ℝ)).eval (Z a)=0) : False := by
  let m := constantRow realOps false (Z a) (Z b)
  let d := pivotDet realOps false m
  let K := scaledBasis realOps false m d
  let p := P.coeff
  let u := p 3
  let v := p 4
  let q : Nat→ℝ := fun j=>u*K 0 j+v*K 1 j
  let slope := L.coeff 1
  let start := L.eval 0
  have dNZ : d≠0 := pivot
  have first : rowDot5 (m 0) p=0 := by
    change rowDot5 (firstRow realOps (Z a)) P.coeff=0
    rw [dot_first_actual actual.degree,actual.firstScalar,mul_zero]
  have anchor : rowDot5 (m 1) p=0 := by
    change rowDot5 (anchorRow realOps (Z a)) P.coeff=0
    rw [dot_anchor_actual actual.degree,anchored,mul_zero]
  have cross : rowDot5 (m 2) p=0 := by
    change rowDot5 (crossRow realOps (Z a) (Z b)) P.coeff=0
    rw [dot_cross_actual actual.degree]
    have paid := actual.cross
    dsimp only at paid ⊢
    rw [paid,mul_zero]
  have span (j : Nat) (hj : j < 5) :
      d*p j=p 3*K 0 j+p 4*K 1 j :=
    scaled_basis_span_no_early m p first anchor cross j hj
  have scalar (j : Nat) (hj : j < 5) :
      primitiveX5 realOps q (Z j)=420*(Z j-Z a)*
        eval5 realOps q (Z j)*(start+slope*Z j) := by
    rw [show primitiveX5 realOps q (Z j)=d*primitiveX5 realOps p (Z j) from kernel_primitive_two span _,
      show eval5 realOps q (Z j)=d*eval5 realOps p (Z j) from kernel_eval_two span _]
    change d*primitiveX5 realOps P.coeff (Z j)=420*(Z j-Z a)*
      (d*eval5 realOps P.coeff (Z j))*(start+slope*Z j)
    rw [primitiveX5_actual_coeffs actual.degree,eval5_actual_coeffs actual.degree,
      actual.firstRead (Z j) (model j hj),degree_one_paid_eval actual.firstFactorDegree]
    simp only [start,slope]
    ring
  let w : Fin 3→ℝ := ![1,-(420*start),-(420*slope)]
  have wNZ : w≠0 := by
    intro gone
    have h := congrFun gone (0:Fin 3)
    norm_num [w] at h
  have vanish (row : Fin 4) : trueSample false Z a K u v row.val=0 := by
    unfold trueSample
    apply det3_zero_of_kernel wNZ
    intro j
    let c := skip a (skip row.val j.val)
    let x := Z c
    have read := scalar c (double_skip_inside a row.val j)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    change primitiveX5 realOps q x*1+
      (((x-Z a)*eval5 realOps q x)*(-(420*start))+
       ((x*((x-Z a)*eval5 realOps q x))*(-(420*slope))+0))=0
    change primitiveX5 realOps q (Z c)*1+
      (((Z c-Z a)*eval5 realOps q (Z c))*(-(420*start))+
       ((Z c*((Z c-Z a)*eval5 realOps q (Z c)))*(-(420*slope))+0))=0
    rw [read]
    ring
  obtain ⟨uz,vz⟩ := square_test_only_zero false Z a b square vanish
  apply actual.nonzero
  apply degree_four_zero_of_five_coeffs actual.degree
  intro j hj
  have paid := span j hj
  change d*p j=u*K 0 j+v*K 1 j at paid
  rw [uz,vz,zero_mul,zero_mul,add_zero] at paid
  exact (mul_eq_zero.mp paid).resolve_left dNZ

#print axioms no_early_numeric_zero_rank_false

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
