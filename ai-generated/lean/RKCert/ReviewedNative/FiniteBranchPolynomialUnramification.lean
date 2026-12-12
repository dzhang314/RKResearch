module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-! Exact unramification of a finite t-adic polynomial floor.
The underlying coefficient embedding is injective, not a
finite-residue map. Both padded resultant dimensions are retained. -/
namespace RKResearch.Certified.FiniteBranchSeparation
open Polynomial

variable {A K : Type*} [CommRing A] [CommRing K]

noncomputable def ramifiedPolynomialMap (j : A→+*K) (e : ℕ) : A[X]→+*K[X] :=
  (Polynomial.expand K e).toRingHom.comp (Polynomial.mapRingHom j)

theorem ramified_polynomial_map_X (j : A→+*K) (e : ℕ) :
    ramifiedPolynomialMap j e (X:A[X])=(X:K[X])^e := by
  change Polynomial.expand K e ((X:A[X]).map j)=(X:K[X])^e
  rw [Polynomial.map_X,Polynomial.expand_X]

theorem ramified_polynomial_map_coeff (j : A→+*K) (e : ℕ) (positive : 0<e)
    (P : A[X]) (k : ℕ) :
    (ramifiedPolynomialMap j e P).coeff (e*k)=j (P.coeff k) := by
  change (Polynomial.expand K e (P.map j)).coeff (e*k)=j (P.coeff k)
  rw [Polynomial.coeff_expand_mul' positive,Polynomial.coeff_map]

theorem exact_resultant_floor_of_ramified_polynomial_floor (P I : (A[X])[X]) (j : A→+*K)
    (injective : Function.Injective j) (e m n L : ℕ) (positive : 0<e)
    (fit : (X:K[X])^(e*L)∣
      (P.map (ramifiedPolynomialMap j e)).resultant (I.map (ramifiedPolynomialMap j e)) m n) :
    (X:A[X])^L∣P.resultant I m n := by
  rw [resultant_map_map] at fit
  apply X_pow_dvd_iff.mpr
  intro k hk
  have h := X_pow_dvd_iff.mp fit (e*k) (Nat.mul_lt_mul_of_pos_left hk positive)
  apply injective
  simpa only [ramified_polynomial_map_coeff j e positive,map_zero] using h

end RKResearch.Certified.FiniteBranchSeparation
