module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact ascending coefficient lists, with affine Horner operations.
Use the existing Horner evaluator for the polynomial represented by
a list; no polynomial expansion or noncomputable numeric equality. -/
namespace RKResearch.Certified.AffineCoefficientList
open Polynomial
open Graded.DepthNine.RegularClock.KroneckerSource

variable {R : Type*} [CommRing R]

def add : List R→List R→List R
  | [],q=>q
  | p,[]=>p
  | a::p,b::q=>(a+b)::add p q

def scale (a : R) (p : List R) : List R := p.map (fun c=>a*c)

def affineMul (a b : R) (p : List R) : List R :=
  add (scale a p) (0::scale b p)

def affineHorner (a b : R) : List (List R)→List R
  | []=>[]
  | p::q=>add p (affineMul a b (affineHorner a b q))

noncomputable def polynomial (p : List R) : R[X] := horner X (p.map C)

noncomputable def affinePolynomial (a b : R) : R[X] := C a+C b*X

theorem polynomial_cons (a : R) (p : List R) :
    polynomial (a::p)=C a+X*polynomial p := rfl

theorem polynomial_singleton (a : R) : polynomial [a]=C a := by
  simp [polynomial,horner]

theorem polynomial_coeff (p : List R) (i : ℕ) :
    (polynomial p).coeff i=p.getD i 0 := by
  induction p generalizing i with
  | nil=>simp [polynomial,horner]
  | cons a p ih=>
    cases i with
    | zero=>rw [polynomial_cons,coeff_add,coeff_C_zero,coeff_X_mul_zero,
        add_zero,List.getD_cons_zero]
    | succ i=>
      rw [polynomial_cons,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih i

theorem polynomial_add (p q : List R) :
    polynomial (add p q)=polynomial p+polynomial q := by
  induction p generalizing q with
  | nil=>simp [add,polynomial,horner]
  | cons a p ih=>
    cases q with
    | nil=>simp [add,polynomial,horner]
    | cons b q=>
      change polynomial ((a+b)::add p q)=polynomial (a::p)+polynomial (b::q)
      rw [polynomial_cons,polynomial_cons,polynomial_cons,ih,map_add]
      ring

theorem polynomial_scale (a : R) (p : List R) :
    polynomial (scale a p)=C a*polynomial p := by
  induction p with
  | nil=>simp [scale,polynomial,horner]
  | cons c p ih=>
    change polynomial ((a*c)::scale a p)=C a*polynomial (c::p)
    rw [polynomial_cons,polynomial_cons,ih,map_mul]
    ring

theorem polynomial_affine_mul (a b : R) (p : List R) :
    polynomial (affineMul a b p)=affinePolynomial a b*polynomial p := by
  rw [affineMul,polynomial_add,polynomial_cons,polynomial_scale,polynomial_scale,map_zero,zero_add]
  unfold affinePolynomial
  ring

theorem polynomial_affine_horner (a b : R) (p : List (List R)) :
    polynomial (affineHorner a b p)=horner (affinePolynomial a b) (p.map polynomial) := by
  induction p with
  | nil=>rfl
  | cons c p ih=>
    simp only [affineHorner,polynomial_add,polynomial_affine_mul,ih,List.map_cons,horner]

end RKResearch.Certified.AffineCoefficientList
