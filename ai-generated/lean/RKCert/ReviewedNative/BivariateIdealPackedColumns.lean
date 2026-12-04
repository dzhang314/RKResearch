module

public import RKCert.ReviewedNative.BivariateSparsePackedColumns
public import RKCert.ReviewedNative.BivariateResiduePacked
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace RKResearch.Certified.Graded.NativePencilProjection

open Polynomial IntegerPolyRootReplay BivariateResidue
open DepthNine.RegularClock.FrontClock.Split337

/-- Verify a residue multiplication by independent coefficient columns
rather than one packed evaluation in both variables. -/
def productDifferenceColumn (a b c : Tensor) (n : ℕ) : Packing.Expr :=
  .minus (sparseConvolutionColumn a b n (n+1)) (.atom (c.getD n []))

def idealColumn (m : Moduli) (w : IdealWitness) (n : ℕ) : Packing.Expr :=
  .plus (.plus (sparseConvolutionColumn [m.diagonal] w.diagonalQuotient n (n+1))
    (sparseConvolutionColumn m.opening w.openingQuotient n (n+1)))
    (sparseConvolutionColumn [[m.prime]] w.primeQuotient n (n+1))

def idealCheckColumn (base : ℕ) (m : Moduli) (a b c : Tensor) (w : IdealWitness) (n : ℕ) : Bool :=
  Packing.equalCheck base (productDifferenceColumn a b c n) (idealColumn m w n)

theorem difference_column_read (a b c : Tensor) (n : ℕ) :
    Packing.read (X : ZPoly) (productDifferenceColumn a b c n)=
      (tensorPolynomial a*tensorPolynomial b-tensorPolynomial c).coeff n := by
  simp only [productDifferenceColumn,Packing.read,sparseConvolution_read,read_productColumn,
    Polynomial.coeff_sub,tensorPolynomial_coeff]

theorem ideal_column_read (m : Moduli) (w : IdealWitness) (n : ℕ) :
    Packing.read (X : ZPoly) (idealColumn m w n)=
      (tensorPolynomial [m.diagonal]*tensorPolynomial w.diagonalQuotient+
       tensorPolynomial m.opening*tensorPolynomial w.openingQuotient+
       tensorPolynomial [[m.prime]]*tensorPolynomial w.primeQuotient).coeff n := by
  simp only [idealColumn,Packing.read,sparseConvolution_read,read_productColumn,Polynomial.coeff_add]

theorem product_degree_of_lengths (a b : Tensor) (n : ℕ)
    (h : a.length-1+(b.length-1)≤n) :
    (tensorPolynomial a*tensorPolynomial b).natDegree≤n :=
  natDegree_mul_le.trans ((Nat.add_le_add (tensorPolynomial_degree a) (tensorPolynomial_degree b)).trans h)

theorem ideal_polynomial_identity (m : Moduli) (a b c : Tensor) (w : IdealWitness) (base n : ℕ)
    (hL : a.length-1+(b.length-1)≤n) (hC : c.length-1≤n)
    (hD : w.diagonalQuotient.length-1≤n)
    (hO : m.opening.length-1+(w.openingQuotient.length-1)≤n)
    (hP : w.primeQuotient.length-1≤n)
    (ok : ∀ j : Fin (n+1), idealCheckColumn base m a b c w j.val=true) :
    tensorPolynomial a*tensorPolynomial b-tensorPolynomial c=
      tensorPolynomial [m.diagonal]*tensorPolynomial w.diagonalQuotient+
      tensorPolynomial m.opening*tensorPolynomial w.openingQuotient+
      tensorPolynomial [[m.prime]]*tensorPolynomial w.primeQuotient := by
  have coeff_eq (j : ℕ) :
      (tensorPolynomial a*tensorPolynomial b-tensorPolynomial c).coeff j=
        (tensorPolynomial [m.diagonal]*tensorPolynomial w.diagonalQuotient+
         tensorPolynomial m.opening*tensorPolynomial w.openingQuotient+
         tensorPolynomial [[m.prime]]*tensorPolynomial w.primeQuotient).coeff j := by
    by_cases hj : j≤n
    · have p := Packing.eq_of_packed (X : ZPoly) (ok ⟨j,by omega⟩)
      rw [difference_column_read,ideal_column_read] at p
      exact p
    · have dL := product_degree_of_lengths a b n hL
      have dC := (tensorPolynomial_degree c).trans hC
      have dD := product_degree_of_lengths [m.diagonal] w.diagonalQuotient n (by simpa using hD)
      have dO := product_degree_of_lengths m.opening w.openingQuotient n hO
      have dP := product_degree_of_lengths [[m.prime]] w.primeQuotient n (by simpa using hP)
      have nt : n<j := by omega
      simp only [coeff_sub,coeff_add,coeff_eq_zero_of_natDegree_lt (dL.trans_lt nt),
        coeff_eq_zero_of_natDegree_lt (dC.trans_lt nt),coeff_eq_zero_of_natDegree_lt (dD.trans_lt nt),
        coeff_eq_zero_of_natDegree_lt (dO.trans_lt nt),coeff_eq_zero_of_natDegree_lt (dP.trans_lt nt),
        add_zero,sub_self]
  ext j k
  exact congrArg (fun q : ZPoly => q.coeff k) (coeff_eq j)

theorem read_ideal_by_columns {K : Type*} [Field K] {u g : K}
    {m : Moduli} (root : RootCondition m u g) {a b c : Tensor} {w : IdealWitness} {base n : ℕ}
    (hL : a.length-1+(b.length-1)≤n) (hC : c.length-1≤n)
    (hD : w.diagonalQuotient.length-1≤n)
    (hO : m.opening.length-1+(w.openingQuotient.length-1)≤n)
    (hP : w.primeQuotient.length-1≤n)
    (ok : ∀ j : Fin (n+1), idealCheckColumn base m a b c w j.val=true) :
    evaluate u g a*evaluate u g b=evaluate u g c := by
  have h := congrArg (tEval u g) (ideal_polynomial_identity m a b c w base n hL hC hD hO hP ok)
  have d : evaluate u g [m.diagonal]=0 := by
    simpa only [evaluate,mul_zero,add_zero] using root.diagonal
  have p : evaluate u g [[m.prime]]=0 := by
    simpa only [evaluate,IntegerPolyRootReplay.eval,mul_zero,add_zero] using root.char
  simp only [map_sub,map_mul,map_add,tensorPolynomial_read,←eval_tensor_eq,d,p,root.opening,
    zero_mul,add_zero] at h
  exact sub_eq_zero.mp h

end RKResearch.Certified.Graded.NativePencilProjection
