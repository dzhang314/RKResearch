module

public import RKCert.ReviewedNative.SDIRK9GradedRoleCoverage
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! From the actual bilinear role identities to equations between dense
vectors and rows. Neither an output weight nor a stage tap is cancelled. -/
namespace RKResearch.Certified.SDIRK9Graded
open IndexedBilinearReceipts
open scoped BigOperators Matrix

abbrev Axis := Fin 14

variable {F : Type*} [CommRing F]

theorem read_dotTerms (f : Nat→F) (m : Nat) (c : ℤ) (x y : Nat→Nat) :
    IndexedBilinearReceipts.read f (dotTerms m c x y)=(c:F)*∑ i:Fin m,f (x i)*f (y i) := by
  induction m with
  | zero => simp [dotTerms,IndexedBilinearReceipts.read]
  | succ m ih =>
    have he : dotTerms (m+1) c x y=dotTerms m c x y++[⟨c,x m,y m⟩] := by
      simp only [dotTerms,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [he,read_append,ih,Fin.sum_univ_castSucc]
    simp only [IndexedBilinearReceipts.read,Monomial.value,add_zero,Fin.val_castSucc,Fin.val_last]
    ring

structure Paid (D : Symbols) (f : Nat→F) : Prop where
  zero : f D.nullIdx=0
  unit : f D.unitIdx=1
  rows : CoveredRoles (fun g=>IndexedBilinearReceipts.read f (g.terms D)=0)

def lowVec (D : Symbols) (f : Nat→F) (n : Nat) (a : Fin (loCount n)) (h : Axis) : F := f (D.low n a h)
def highVec (D : Symbols) (f : Nat→F) (n : Nat) (t : Fin (hiCount n)) (h : Axis) : F := f (D.high n t h)
def midVec (D : Symbols) (f : Nat→F) (i j : Nat) (a : Fin (loCount i)) (b : Fin (loCount j))
    (h : Axis) : F := f (D.boundaryVec (i+j) (joinNumber i j a b) h)
def timesMat (D : Symbols) (f : Nat→F) (v : Bool) (n : Nat) (a : Fin (loCount n)) :
    Matrix Axis Axis F := Matrix.of fun i j=>f (D.mulEntry v n a i j)
def terminal (D : Symbols) (f : Nat→F) (n : Nat) (h : Axis) : F :=
  if h.val<13 then (n:F)*f (D.w h) else -1

variable {D : Symbols} {f : Nat→F}

theorem Paid.forward (P : Paid D f) (n : Nat) (a : Fin (loCount n)) (h : Fin 13) :
    f (D.acted n a h)=(n:F)*∑ i:Fin 13,f (D.A h i)*f (D.low n a i) := by
  have q := (P.rows.low n a).1 h
  simp only [Role.terms,read_append,read_dotTerms,Int.cast_natCast,IndexedBilinearReceipts.read,Monomial.value,
    Int.cast_neg,Int.cast_one,neg_one_mul,P.unit,mul_one,add_zero] at q
  linear_combination -q

theorem Paid.pair (P : Paid D f) (v : Bool) (n : Nat) (a : Fin (loCount n))
    (h : Fin 13) (live : first h=true) :
    f (D.mixed v n a h) = -f (D.prod h)*f (D.operand v n a (h+1)) ∧
    f (D.added v n a h) = f (D.operand v n a h)+f (D.sum h)*f (D.operand v n a (h+1)) := by
  obtain ⟨m,s⟩ := (P.rows.low n a).2.1 v h live
  simp only [Role.terms,IndexedBilinearReceipts.read,Monomial.value,Int.cast_neg,Int.cast_one,neg_one_mul,
    one_mul,P.unit,mul_one,add_zero] at m s
  exact ⟨by linear_combination -m,by linear_combination -s⟩

theorem Paid.smallOutput (P : Paid D f) (n : Nat) (a : Fin (loCount n)) :
    (n:F)*(∑ h:Fin 13,f (D.w h)*f (D.low n a h))=f (D.low n a 13) := by
  have q := (P.rows.low n a).2.2
  simp only [Role.terms,read_append,read_dotTerms,Int.cast_natCast,IndexedBilinearReceipts.read,Monomial.value,
    Int.cast_neg,Int.cast_one,neg_one_mul,P.unit,mul_one,add_zero] at q
  linear_combination q

theorem Paid.smallJoin (P : Paid D f) (i j : Nat) (a : Fin (loCount i)) (b : Fin (loCount j))
    (bound : i+j≤4) (h : Axis) :
    (timesMat D f true j b *ᵥ lowVec D f i a) h=
      ∑ t : Fin (loCount (i+j)),f (D.lowCoord (i+j) (joinNumber i j a b) t)*lowVec D f (i+j) t h := by
  have q := (P.rows.mid i j a b).1 bound h
  simp only [Role.terms,read_append,read_dotTerms,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul] at q
  change (∑ k : Axis,f (D.mulEntry true j b h k)*f (D.low i a k))=_
  change _=∑ t : Fin (loCount (i+j)),_ * f (D.low (i+j) t h)
  linear_combination q

theorem Paid.midWitness (P : Paid D f) (i j : Nat) (a : Fin (loCount i)) (b : Fin (loCount j))
    (large : 4<i+j) : timesMat D f true j b *ᵥ lowVec D f i a=midVec D f i j a b := by
  funext h
  have q := ((P.rows.mid i j a b).2 large).1 h
  simp only [Role.terms,read_append,read_dotTerms,Int.cast_one,IndexedBilinearReceipts.read,Monomial.value,
    Int.cast_neg,neg_one_mul,one_mul,P.unit,mul_one,add_zero] at q
  change (∑ k : Axis,f (D.mulEntry true j b h k)*f (D.low i a k))=f (D.boundaryVec (i+j) (joinNumber i j a b) h)
  linear_combination q

theorem Paid.boundary (P : Paid D f) (i j : Nat) (a : Fin (loCount i)) (b : Fin (loCount j))
    (large : 4<i+j) (t : Fin (hiCount (i+j))) :
    highVec D f (i+j) t ⬝ᵥ (timesMat D f true j b *ᵥ lowVec D f i a)=0 := by
  rw [P.midWitness i j a b large,dotProduct_comm]
  have q := ((P.rows.mid i j a b).2 large).2 t
  change (∑ k : Axis,f (D.boundaryVec (i+j) (joinNumber i j a b) k)*f (D.high (i+j) t k))=0
  simpa only [Role.terms,read_dotTerms,Int.cast_one,one_mul] using q

theorem Paid.lastSource (P : Paid D f) (n : Nat) (lo : 5≤n) (hi : n≤9) (h : Axis) :
    terminal D f n h=∑ t:Fin (hiCount n),f (D.highCoord n 0 t)*highVec D f n t h := by
  have q := P.rows.source n lo hi h
  unfold terminal highVec
  by_cases b : h.val<13 <;>
    simp only [Role.terms,b,ite_true,ite_false,read_append,read_dotTerms,IndexedBilinearReceipts.read,Monomial.value,Int.cast_natCast,
      Int.cast_neg,Int.cast_one,neg_one_mul,P.unit,mul_one,add_zero] at q ⊢ <;> linear_combination q

end RKResearch.Certified.SDIRK9Graded
