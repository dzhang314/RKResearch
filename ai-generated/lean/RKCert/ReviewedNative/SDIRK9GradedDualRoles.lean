module

public import RKCert.ReviewedNative.SDIRK9GradedScalarRoles
public import RKCert.ReviewedNative.AffineLastMatrix
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The two genuine late pullbacks. With a small right operand the
varying input sees just its multiplication matrix. With a small left
operand it also sees the actual stage matrix in transposed order. -/
namespace RKResearch.Certified.SDIRK9Graded
open IndexedBilinearReceipts AffineLastMatrix
open scoped Matrix BigOperators
variable {F : Type*} [CommRing F] {D : Symbols} {f : Nat→F}

def denseBase (D : Symbols) (f : Nat→F) : Matrix (Fin 13) (Fin 13) F :=
  Matrix.of fun i j=>f (D.A i j)

def gradeMatrix (D : Symbols) (f : Nat→F) (n : Nat) : Matrix Axis Axis F :=
  extend ((n:F) • denseBase D f) 1

theorem Paid.adjCoord (P : Paid D f) (n k : Nat) (hn : 5≤n) (up : n≤9)
    (a : Fin (loCount k)) (t : Fin (hiCount (n+k))) (h : Fin 13) :
    ((highVec D f (n+k) t) ᵥ* timesMat D f false k a) h.castSucc=
      f (D.adj n (dualNumber n k a t true) h) := by
  have q := (P.rows.back n hn up k a t).1 h
  simp only [Role.terms,read_append,read_dotTerms,Int.cast_one,IndexedBilinearReceipts.read,Monomial.value,
    Int.cast_neg,neg_one_mul,one_mul,P.unit,mul_one,add_zero] at q
  change (∑ i : Axis,f (D.high (n+k) t i)*f (D.mulEntry false k a i h))=_
  linear_combination q

theorem Paid.leftPull (P : Paid D f) (n k : Nat) (hn : 5≤n) (up : n≤9)
    (a : Fin (loCount k)) (t : Fin (hiCount (n+k))) (h : Axis) :
    ((highVec D f (n+k) t) ᵥ* timesMat D f true k a) h=
      ∑ i : Fin (hiCount n),f (D.highCoord n (dualNumber n k a t false) i)*highVec D f n i h := by
  have q := (P.rows.back n hn up k a t).2 false h
  change IndexedBilinearReceipts.read f (dotTerms 14 1 (D.high (n+k) t) (fun j=>D.mulEntry true k a j h) ++
    dotTerms (hiCount n) (-1) (D.highCoord n (dualNumber n k a t false)) (fun l=>D.high n l h))=0 at q
  rw [read_append,read_dotTerms,read_dotTerms] at q
  change (∑ j : Axis,f (D.high (n+k) t j)*f (D.mulEntry true k a j h))=
    ∑ j : Fin (hiCount n),_*f (D.high n j h)
  push_cast at q
  linear_combination q

theorem Paid.rightPull (P : Paid D f) (n k : Nat) (hn : 5≤n) (up : n≤9)
    (a : Fin (loCount k)) (t : Fin (hiCount (n+k))) (h : Axis) :
    (((highVec D f (n+k) t) ᵥ* timesMat D f false k a) ᵥ* gradeMatrix D f n) h=
      ∑ i : Fin (hiCount n),f (D.highCoord n (dualNumber n k a t true) i)*highVec D f n i h := by
  have q := (P.rows.back n hn up k a t).2 true h
  induction h using Fin.lastCases with
  | last =>
    change IndexedBilinearReceipts.read f (dotTerms 14 1 (D.high (n+k) t) (fun j=>D.mulEntry false k a j 13) ++
      dotTerms (hiCount n) (-1) (D.highCoord n (dualNumber n k a t true)) (fun l=>D.high n l 13))=0 at q
    rw [read_append,read_dotTerms,read_dotTerms] at q
    rw [gradeMatrix,row_last,mul_one]
    change (∑ j : Axis,f (D.high (n+k) t j)*f (D.mulEntry false k a j 13))=
      ∑ j : Fin (hiCount n),_*f (D.high n j 13)
    push_cast at q
    linear_combination q
  | cast h =>
    have hlt : h.val<13 := h.isLt
    simp only [Role.terms,Fin.val_castSucc,Bool.true_and,hlt,decide_true,ite_true,
      read_append,read_dotTerms] at q
    rw [gradeMatrix,row_front]
    change (∑ j:Fin 13, ((highVec D f (n+k) t) ᵥ* timesMat D f false k a) j.castSucc *
      ((n:F)*f (D.A j h)))=_
    simp_rw [P.adjCoord n k hn up a t]
    rw [show (∑ j:Fin 13,f (D.adj n (dualNumber n k a t true) j)*((n:F)*f (D.A j h)))=
      (n:F)*∑ j:Fin 13,f (D.adj n (dualNumber n k a t true) j)*f (D.A j h) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _=>mul_left_comm _ _ _)]
    unfold highVec
    simp only [Fin.val_castSucc]
    push_cast at q
    linear_combination q

end RKResearch.Certified.SDIRK9Graded
