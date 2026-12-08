module

public import RKCert.ReviewedNative.BivariateSparsePackedColumns
public import RKCert.ReviewedNative.IntegerPackedModularCongruence
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Keep the outer polynomial symbolic in a short diagonal
quotient. Each independent coefficient check validates a
quotient-remainder identity, including in rings with zero
divisors. No bivariate coefficient product is expanded in Lean. -/
namespace RKResearch.Certified.Graded.NativePencilProjection
open Polynomial IntegerPolyRootReplay
open IntegerPolyRootReplay.Kronecker
open DepthNine.RegularClock.FrontClock.Split337

private theorem packed_read_ring_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A→+*B) (x : A) (e : Packing.Expr) :
    f (Packing.read x e)=Packing.read (f x) e := by
  induction e <;> simp_all only [Packing.read,Kronecker.map_horner,map_add,map_sub,map_mul,map_intCast]

variable {R : Type*} [CommRing R]

noncomputable def columnEvalHom (x : R) : ZPoly→+*R :=
  eval₂RingHom (Int.castRingHom R) x

private theorem column_eval_X (x : R) : columnEvalHom x (X:ZPoly)=x := by
  simp [columnEvalHom]

noncomputable def columnPolynomial (x : R) (A : List ZP) : R[X] :=
  (tensorPolynomial A).map (columnEvalHom x)

theorem column_polynomial_coeff (x : R) (A : List ZP) (n : ℕ) :
    (columnPolynomial x A).coeff n=eval (A.getD n []) x := by
  unfold columnPolynomial
  rw [Polynomial.coeff_map,tensorPolynomial_coeff,Kronecker.map_horner,column_eval_X]

theorem column_polynomial_degree (x : R) (A : List ZP) :
    (columnPolynomial x A).natDegree≤A.length-1 :=
  natDegree_map_le.trans (tensorPolynomial_degree A)

theorem column_product_read (x : R) (A B : List ZP) (n : ℕ) :
    (columnPolynomial x A*columnPolynomial x B).coeff n=
      Packing.read x (convolutionColumn A B n (n+1)) := by
  have h:=congrArg (columnEvalHom x) (read_productColumn A B n)
  rw [packed_read_ring_map,column_eval_X,←Polynomial.coeff_map,Polynomial.map_mul] at h
  exact h.symm

def quotientRemainderColumn (F G Q rem : List ZP) (n : ℕ) : Packing.Expr :=
  .minus (.atom (F.getD n []))
    (.plus (.atom (rem.getD n [])) (sparseConvolutionColumn G Q n (n+1)))

theorem quotient_remainder_column_read (x : R) (F G Q rem : List ZP) (n : ℕ) :
    Packing.read x (quotientRemainderColumn F G Q rem n)=
      (columnPolynomial x F-(columnPolynomial x rem+
        columnPolynomial x G*columnPolynomial x Q)).coeff n := by
  simp only [quotientRemainderColumn,Packing.read,sparseConvolution_read,
    coeff_sub,coeff_add,column_polynomial_coeff,column_product_read]

def quotientRemainderCheck (p a : Int) (k slots : ℕ) (F G Q rem : List ZP) (n : ℕ) : Bool :=
  let e:=quotientRemainderColumn F G Q rem n
  Packing.binomialCheck p a k slots e &&
    decide ((Packing.binomialCandidate p a k slots e).residue=[])

/-- Exact polynomial identity in every ring with the two
displayed scalar relations. The list-length bounds also pay
all unexamined high outer coefficients. -/
theorem checked_column_quotient_remainder (x : R) {p a : Int} {k slots d : ℕ}
    (root : x^k=(a:R)) (char : (p:R)=0)
    {F G Q rem : List ZP} (fBound : F.length-1≤d) (rBound : rem.length-1≤d)
    (mulBound : G.length-1+(Q.length-1)≤d)
    (checked : ∀n : Fin (d+1),quotientRemainderCheck p a k slots F G Q rem n.val=true) :
    columnPolynomial x F=columnPolynomial x rem+
      columnPolynomial x G*columnPolynomial x Q := by
  have dbF := (column_polynomial_degree x F).trans fBound
  have dbR := (column_polynomial_degree x rem).trans rBound
  have dbP : (columnPolynomial x G*columnPolynomial x Q).natDegree≤d :=
    (natDegree_mul_le_of_le (column_polynomial_degree x G)
      (column_polynomial_degree x Q)).trans mulBound
  have dbS := natDegree_add_le_of_degree_le dbR dbP
  apply Polynomial.ext
  intro n
  by_cases h : n≤d
  · let e:=quotientRemainderColumn F G Q rem n
    have ck : (Packing.binomialCheck p a k slots e &&
        decide ((Packing.binomialCandidate p a k slots e).residue=[]))=true :=
      checked ⟨n,by omega⟩
    obtain ⟨valid,empty⟩:=Bool.and_eq_true_iff.mp ck
    have z:=Packing.read_checked_binomial x root char valid
    have out : (Packing.binomialCandidate p a k slots e).residue=[]:=of_decide_eq_true empty
    rw [out,IntegerPolyRootReplay.eval] at z
    change Packing.read x (quotientRemainderColumn F G Q rem n)=0 at z
    rw [quotient_remainder_column_read,coeff_sub] at z
    exact sub_eq_zero.mp z
  · have next : d<n:=Nat.lt_of_not_ge h
    rw [coeff_eq_zero_of_natDegree_lt (dbF.trans_lt next),
      coeff_eq_zero_of_natDegree_lt (dbS.trans_lt next)]

end RKResearch.Certified.Graded.NativePencilProjection
