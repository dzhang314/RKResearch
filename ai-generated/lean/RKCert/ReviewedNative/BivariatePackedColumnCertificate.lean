module

public import RKCert.ReviewedNative.BivariateFibreInverse
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace RKResearch.Certified.Graded.NativePencilProjection

open Polynomial IntegerPolyRootReplay
open DepthNine.RegularClock.FrontClock.Split337

/-- The columns are outer coefficients. Each column is a polynomial in
the inner variable, verified independently with signed integer packing. -/
def convolutionColumn (A B : List ZP) (n : ℕ) : ℕ → Packing.Expr
  | 0 => .atom []
  | k+1 => .plus (convolutionColumn A B n k)
    (.times (.atom (A.getD k [])) (.atom (B.getD (n-k) [])))

theorem read_convolutionColumn (A B : List ZP) (n k : ℕ) :
    Packing.read (X : ZPoly) (convolutionColumn A B n k)=
      ∑ i ∈ Finset.range k, (tensorPolynomial A).coeff i *
        (tensorPolynomial B).coeff (n-i) := by
  induction k with
  | zero =>
    simp only [convolutionColumn,Packing.read,IntegerPolyRootReplay.eval,Finset.range_zero,Finset.sum_empty]
  | succ k ih =>
    simp only [convolutionColumn,Packing.read,ih,Finset.sum_range_succ,tensorPolynomial_coeff]

theorem read_productColumn (A B : List ZP) (n : ℕ) :
    Packing.read (X : ZPoly) (convolutionColumn A B n (n+1))=
      (tensorPolynomial A * tensorPolynomial B).coeff n := by
  rw [read_convolutionColumn,Polynomial.coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (tensorPolynomial A).coeff i*(tensorPolynomial B).coeff j) n).symm

def sumProductColumn (A B E F : List ZP) (n : ℕ) : Packing.Expr :=
  .plus (convolutionColumn A E n (n+1)) (convolutionColumn B F n (n+1))

/-- The degree argument is independent of the packed numerical receipts. -/
theorem sum_product_identity_of_column_checks (A B E F : List ZP) (r : ZP)
    (strideBase d : ℕ) (a : A.length-1+(E.length-1)≤d) (b : B.length-1+(F.length-1)≤d)
    (verified : ∀ n : Fin (d+1), Packing.equalCheck strideBase
      (sumProductColumn A B E F n.val) (.atom (if n.val=0 then r else []))=true) :
    tensorPolynomial A*tensorPolynomial E+tensorPolynomial B*tensorPolynomial F =
      C (IntegerPolyRootReplay.eval r (X : ZPoly)) := by
  have coeffs (n : ℕ) :
      (tensorPolynomial A*tensorPolynomial E+tensorPolynomial B*tensorPolynomial F).coeff n =
        (C (IntegerPolyRootReplay.eval r (X : ZPoly)) : TPoly).coeff n := by
    by_cases h : n≤d
    · have check := Packing.eq_of_packed (X : ZPoly) (verified ⟨n,by omega⟩)
      change Packing.read (X : ZPoly) (convolutionColumn A E n (n+1))+
        Packing.read (X : ZPoly) (convolutionColumn B F n (n+1))=
          IntegerPolyRootReplay.eval (if n=0 then r else []) (X : ZPoly) at check
      rw [read_productColumn,read_productColumn,←coeff_add] at check
      by_cases hn : n=0
      · simpa only [coeff_C,hn,ite_true] using check
      · simpa only [coeff_C,hn,ite_false,IntegerPolyRootReplay.eval] using check
    · have q₁ : (tensorPolynomial A * tensorPolynomial E).natDegree≤d :=
        natDegree_mul_le.trans
          ((Nat.add_le_add (tensorPolynomial_degree A) (tensorPolynomial_degree E)).trans a)
      have q₂ : (tensorPolynomial B * tensorPolynomial F).natDegree≤d :=
        natDegree_mul_le.trans
          ((Nat.add_le_add (tensorPolynomial_degree B) (tensorPolynomial_degree F)).trans b)
      have hn : 0<n := by omega
      rw [coeff_add,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q₁ (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q₂ (by omega)),coeff_C]
      simp only [hn.ne.symm,ite_false,add_zero]
  ext n j
  exact congrArg (fun P : ZPoly => P.coeff j) (coeffs n)

end RKResearch.Certified.Graded.NativePencilProjection
