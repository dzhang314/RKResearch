module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-! # Certifying an entire scalar fibre by one modular inverse

Only the leading coefficient of the first polynomial must survive reduction.
Neither polynomial has to be monic, irreducible, or squarefree. -/

namespace RKResearch.Certified.Graded.ScalarFibreReduction

open Polynomial

variable {R S T : Type*} [CommRing R] [CommRing S] [IsDomain S] [CommRing T]

/-- Degrees are padded before reducing. Consequently cancellation of the
leading coefficients of the second polynomial does not invalidate the test. -/
theorem resultant_ne_zero_of_reduced_coprime (ρ : R →+* S) (D W : R[X])
    (leading : ρ D.leadingCoeff ≠ 0) (cop : IsCoprime (D.map ρ) (W.map ρ)) :
    D.resultant W ≠ 0 := by
  have hd : (D.map ρ).natDegree = D.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero ρ leading
  have hw : (W.map ρ).natDegree ≤ W.natDegree := natDegree_map_le
  have hc : (D.map ρ).coeff D.natDegree ≠ 0 := by
    simpa only [coeff_map, coeff_natDegree] using leading
  have nz := resultant_ne_zero (D.map ρ) (W.map ρ) cop
  rw [hd] at nz
  have pad := resultant_add_right_deg (D.map ρ) (W.map ρ) D.natDegree (W.map ρ).natDegree
    (W.natDegree - (W.map ρ).natDegree) le_rfl
  rw [Nat.add_sub_of_le hw] at pad
  have reduced : (D.map ρ).resultant (W.map ρ) D.natDegree W.natDegree ≠ 0 := by
    rw [pad]
    exact mul_ne_zero (pow_ne_zero _ hc) nz
  rw [resultant_map_map] at reduced
  intro zero
  exact reduced (by rw [zero, map_zero])

/-- An inverse of the reduction of W modulo the reduction of D excludes a
common root in every target into which the original coefficient ring embeds. -/
theorem eval_ne_zero_of_reduced_inverse (ρ : R →+* S) (ι : R →+* T)
    (faithful : Function.Injective ι) (D W : R[X]) (degree : D.natDegree ≠ 0)
    (leading : ρ D.leadingCoeff ≠ 0) (B : S[X])
    (inverse : D.map ρ ∣ 1 - B * W.map ρ) (x : T) (root : D.eval₂ ι x = 0) :
    W.eval₂ ι x ≠ 0 := by
  obtain ⟨A, ha⟩ := inverse
  have cop : IsCoprime (D.map ρ) (W.map ρ) :=
    ⟨A, B, by rw [mul_comm A (D.map ρ), ← ha, sub_add_cancel]⟩
  have nz := resultant_ne_zero_of_reduced_coprime ρ D W leading cop
  obtain ⟨a, b, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant D W le_rfl le_rfl (Or.inl degree)
  intro common
  have e := congrArg (fun f : R[X] => f.eval₂ ι x) h
  simp only [eval₂_add, eval₂_mul, eval₂_C, root, common, zero_mul, zero_add] at e
  exact nz (faithful (e.symm.trans (map_zero ι).symm))

end RKResearch.Certified.Graded.ScalarFibreReduction
