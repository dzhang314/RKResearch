module

public import RKCert.ReviewedNative.IntegerCapReverseEval
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingClock
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reverse only the diagonal coefficient lists of the original clock
tensor. The two opening variables are unchanged. The actual cap 42
and triangle cap 18 therefore suffice also at a nonintegral diagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay KroneckerSource
open RKResearch.Certified.PolynomialCapRead

def reverseTensorCoeffs (d : ℕ) (t : List (List ZP)) : List (List ZP) :=
  t.map (List.map (capReverse d))

theorem reverse_tensor_triangle (d : ℕ) (t : List (List ZP)) :
    triangleDegree (reverseTensorCoeffs d t)=triangleDegree t := by
  induction t with
  | nil=>rfl
  | cons p t ih=>
    cases t with
    | nil=>simp [reverseTensorCoeffs,triangleDegree]
    | cons q r=>
      change max ((p.map (capReverse d)).length-1)
        (1+triangleDegree (reverseTensorCoeffs d (q::r)))=
          max (p.length-1) (1+triangleDegree (q::r))
      rw [List.length_map,ih]

variable {R : Type*} [CommRing R]

private theorem horner_scalar_factor (z c : R) (t : List R) :
    horner z (t.map (fun x=>c*x))=c*horner z t := by
  induction t with
  | nil=>simp [horner]
  | cons x t ih=>
    simp only [List.map_cons,horner,ih]
    ring

theorem reverse_tensor_eval (x g a b : R) (inverse : x*g=1)
    (d : ℕ) (t : List (List ZP))
    (cap : ∀p∈t,∀f∈p,f.length≤d+1) :
    tensorValue x a b (reverseTensorCoeffs d t)=x^d*tensorValue g a b t := by
  have row (p : List ZP) (hp : p∈t) :
      horner a ((p.map (capReverse d)).map (fun f=>IntegerPolyRootReplay.eval f x))=
        x^d*horner a (p.map (fun f=>IntegerPolyRootReplay.eval f g)) := by
    rw [←horner_scalar_factor a (x^d) (p.map (fun f=>IntegerPolyRootReplay.eval f g))]
    apply congrArg (horner a)
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left (fun f hf=>capReverse_eval x g inverse d f (cap p hp f hf))
  unfold reverseTensorCoeffs tensorValue
  rw [←horner_scalar_factor b (x^d) (t.map (fun p=>horner a (p.map (fun f=>IntegerPolyRootReplay.eval f g))))]
  apply congrArg (horner b)
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p hp
  simpa only [List.map_map,Function.comp_def] using row p hp

/-- At reciprocal zero read just coefficient d of each original
integer list; no reversed 43-entry list needs to be materialized. -/
def tensorDiagonalRead (d : ℕ) (a b : R) (t : List (List ZP)) : R :=
  horner b (t.map (fun p=>horner a (p.map (fun f=>(f.getD d 0:R)))))

theorem reverse_tensor_zero (d : ℕ) (a b : R) (t : List (List ZP)) :
    tensorValue 0 a b (reverseTensorCoeffs d t)=tensorDiagonalRead d a b t := by
  unfold tensorValue reverseTensorCoeffs tensorDiagonalRead
  simp only [List.map_map,Function.comp_def]
  apply congrArg (horner b)
  apply List.map_congr_left
  intro p _
  apply congrArg (horner a)
  apply List.map_congr_left
  intro f _
  exact capReverse_eval_zero d f

def tensorDoubleTop (d : ℕ) (u : R) : ℕ→List (List ZP)→R
  | _, []=>0
  | 0,p::_=>((p.getD 0 []).getD d 0:R)
  | k+1,p::t=>((p.getD (k+1) []).getD d 0:R)+u*tensorDoubleTop d u k t

private theorem reverse_row_getD_zero (d k : ℕ) (p : List ZP) :
    IntegerPolyRootReplay.eval ((p.map (capReverse d)).getD k []) (0:R)=((p.getD k []).getD d 0:R) := by
  induction p generalizing k with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons f p ih=>
    cases k with
    | zero=>exact capReverse_eval_zero d f
    | succ k=>exact ih k

theorem reverse_tensor_opposite_top_zero (d k : ℕ) (u : R) (t : List (List ZP)) :
    tensorOppositeTop 0 u k (reverseTensorCoeffs d t)=tensorDoubleTop d u k t := by
  induction t generalizing k with
  | nil=>cases k <;> rfl
  | cons p t ih=>
    cases k with
    | zero=>exact reverse_row_getD_zero d 0 p
    | succ k=>
      change IntegerPolyRootReplay.eval ((p.map (capReverse d)).getD (k+1) []) (0:R)+
        u*tensorOppositeTop 0 u k (reverseTensorCoeffs d t)=
          ((p.getD (k+1) []).getD d 0:R)+u*tensorDoubleTop d u k t
      rw [reverse_row_getD_zero,ih]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial IntegerPolyRootReplay RegularClock RegularClock.KroneckerSource
open RKResearch.Certified.PolynomialCapRead

private theorem clock_diagonal_length_check :
    SymmetricSource.coefficients.all (fun p=>p.all (fun f=>decide (f.length≤43)))=true := by decide

theorem clock_diagonal_cap :
    ∀p∈SymmetricSource.coefficients,∀f∈p,f.length≤43 := by
  intro p hp f hf
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp clock_diagonal_length_check p hp) f hf)

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def archiveInfinityS (x u : R) : R[X] :=
  tensorValue (C x) (C u+X) (C u*X) (FrontClock.reverseTensorCoeffs 42 SymmetricSource.coefficients)

theorem archive_infinity_S_top (x u : R) :
    AtCap (archiveInfinityS x u) 18
      (FrontClock.tensorOppositeTop x u 18 (FrontClock.reverseTensorCoeffs 42 SymmetricSource.coefficients)) :=
  FrontClock.tensor_opposite_top x u _ 18
    (by rw [FrontClock.reverse_tensor_triangle]; exact coefficients_triangle.le)

theorem archive_infinity_S_top_zero (u : R) :
    AtCap (archiveInfinityS 0 u) 18 (FrontClock.tensorDoubleTop 42 u 18 SymmetricSource.coefficients) := by
  rw [←FrontClock.reverse_tensor_opposite_top_zero]
  exact archive_infinity_S_top 0 u

theorem archive_infinity_S_map (f : R→+*S) (x u : R) :
    (archiveInfinityS x u).map f=archiveInfinityS (f x) (f u) := by
  let F:=mapRingHom f
  have ex : F (C x)=C (f x) := by simp [F]
  have eu : F (C u)=C (f u) := by simp [F]
  have ev : F (X:R[X])=(X:S[X]) := by simp [F]
  have read:=FrontClock.map_tensor F (C x) (C u+X) (C u*X)
    (FrontClock.reverseTensorCoeffs 42 SymmetricSource.coefficients)
  rw [map_add,map_mul,ex,eu,ev] at read
  exact read

theorem archive_infinity_S_evaluate (f : R→+*S) (x u : R) (v : S) :
    (archiveInfinityS x u).eval₂ f v=
      tensorValue (f x) (f u+v) (f u*v) (FrontClock.reverseTensorCoeffs 42 SymmetricSource.coefficients) := by
  let F:=eval₂RingHom f v
  have ex : F (C x)=f x := by simp [F]
  have eu : F (C u)=f u := by simp [F]
  have ev : F (X:R[X])=v := by simp [F]
  change F (tensorValue (C x) (C u+X) (C u*X)
    (FrontClock.reverseTensorCoeffs 42 SymmetricSource.coefficients))=_
  rw [FrontClock.map_tensor,map_add,map_mul,ex,eu,ev]

/-- Transfer of the literal reciprocal normalization, with
the inverse equation explicit. This is the physical clock zero. -/
theorem archive_infinity_S_eval₂ (f : R→+*S) (x u : R) (g v : S)
    (inverse : f x*g=1) :
    (archiveInfinityS x u).eval₂ f v=(f x)^42*
      tensorValue g (f u+v) (f u*v) SymmetricSource.coefficients := by
  rw [archive_infinity_S_evaluate]
  exact FrontClock.reverse_tensor_eval (f x) g (f u+v) (f u*v) inverse 42 _ clock_diagonal_cap

theorem archive_infinity_S_zero_eval (u v : R) :
    (archiveInfinityS 0 u).eval v=
      FrontClock.tensorDiagonalRead 42 (u+v) (u*v) SymmetricSource.coefficients := by
  rw [←eval₂_id]
  rw [archive_infinity_S_evaluate]
  exact FrontClock.reverse_tensor_zero 42 (u+v) (u*v) SymmetricSource.coefficients

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
