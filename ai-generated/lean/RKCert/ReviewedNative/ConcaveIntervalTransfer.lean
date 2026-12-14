module

public import RKCert.ReviewedNative.ConcaveIntervalWitness
public import RKCert.ReviewedNative.FormalIntervalTransfer
public import RKCert.ReviewedNative.UnitPolynomialSpacingReal
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKCert.ReviewedNative.FiniteGaussianNodalLift

open Polynomial UnitBetaSquareMass
open scoped BigOperators

/-- The finite coefficient chart is used only over the Archimedean field ℝ. -/
private noncomputable def coefficientPolynomial {F : Type*} [CommSemiring F] {d : ℕ}
    (x : Fin (d+1) → F) : F[X] :=
  ∑ i, C (x i)*(X : F[X])^i.val

private theorem coefficientPolynomial_degree {F : Type*} [Field F]
    {d : ℕ} (x : Fin (d+1) → F) : (coefficientPolynomial x).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ i.isLt)

private theorem coefficientPolynomial_map {F G : Type*} [CommSemiring F] [CommSemiring G]
    {d : ℕ} (e : F →+* G) (x : Fin (d+1) → F) :
    (coefficientPolynomial x).map e = coefficientPolynomial (fun i => e (x i)) := by
  simp only [coefficientPolynomial, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_C, map_X]

private theorem continuous_coefficient_square {d : ℕ} (J : ℝ[X] →ₗ[ℝ] ℝ) :
    Continuous (fun x : Fin (d+1) → ℝ => J ((coefficientPolynomial x)^2)) := by
  have expand (x : Fin (d+1) → ℝ) :
      J ((coefficientPolynomial x)^2) =
        ∑ i, ∑ j, (x i * x j) * J ((X : ℝ[X])^(i.val+j.val)) := by
    rw [coefficientPolynomial, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have eq : (C (x i)*(X : ℝ[X])^i.val)*(C (x j)*X^j.val) =
        C (x i*x j)*X^(i.val+j.val) := by
      rw [C_mul, pow_add]
      ac_rfl
    rw [eq]
    simpa only [Polynomial.smul_eq_C_mul, smul_eq_mul] using
      J.map_smul (x i*x j) ((X : ℝ[X])^(i.val+j.val))
  simp_rw [expand]
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    ((continuous_apply i).mul (continuous_apply j)).mul continuous_const))

/-- Density acts in one finite coefficient space, so one rational
polynomial preserves every strict square inequality of a finite family. -/
theorem exists_rational_common_square {ι : Type*} [Finite ι] (J : ι → ℝ[X] →ₗ[ℝ] ℝ)
    {Q : ℝ[X]} {d : ℕ} (qd : Q.natDegree ≤ d) (pos : ∀ i, 0 < J i (Q^2)) :
    ∃ B : ℚ[X], B.natDegree ≤ d ∧ ∀ i, 0 < J i ((B.map (Rat.castHom ℝ))^2) := by
  let U : Set (Fin (d+1) → ℝ) := {x | ∀ i, 0 < J i ((coefficientPolynomial x)^2)}
  have openU : IsOpen U := by
    rw [show U = ⋂ i, {x | 0 < J i ((coefficientPolynomial x)^2)} by ext x; simp [U]]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
      (continuous_coefficient_square (J i)))
  have same : coefficientPolynomial (fun i : Fin (d+1) => Q.coeff i) = Q := by
    rw [coefficientPolynomial,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => C (Q.coeff i)*(X : ℝ[X])^i) (d+1)]
    exact (Q.as_sum_range_C_mul_X_pow' (lt_of_le_of_lt qd (Nat.lt_succ_self d))).symm
  have nonempty : U.Nonempty := by
    refine ⟨fun i => Q.coeff i, ?_⟩
    change ∀ i, 0 < J i ((coefficientPolynomial (fun j : Fin (d+1) => Q.coeff j))^2)
    simpa only [same] using pos
  have dense : DenseRange (fun (a : Fin (d+1) → ℚ) i => (a i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨x, hx⟩ := dense.exists_mem_open openU nonempty
  refine ⟨coefficientPolynomial x, coefficientPolynomial_degree x, fun i => ?_⟩
  rw [coefficientPolynomial_map]
  exact hx i

private theorem cast_interval_mass {K : Type*} [Field K] [CharZero K]
    (H B : ℚ[X]) (l r : ℚ) :
    mass ((H.map (Rat.castHom K)) *
      (intervalFactor (l : K) (r : K)*(B.map (Rat.castHom K))^2)) =
      ((mass (H*(intervalFactor l r*B^2)) : ℚ) : K) := by
  change _ = (Rat.castHom K) _
  rw [← mass_map (Rat.castHom K)]
  simp only [Polynomial.map_mul, Polynomial.map_pow, intervalFactor,
    Polynomial.map_sub, map_C, map_X]
  simp only [Rat.coe_castHom]

theorem ThreeBetaIntervalWitness.transferFromReal
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {l r : ℚ} (h : ThreeBetaIntervalWitness d (l : ℝ) (r : ℝ)) :
    ThreeBetaIntervalWitness d (l : K) (r : K) := by
  obtain ⟨Q, qd, afterX, afterY, afterXY⟩ := h
  let J (i : Fin 3) : ℝ[X] →ₗ[ℝ] ℝ :=
    weighted mass ((if i = 0 then X else if i = 1 then 1-X else X*(1-X)) *
      intervalFactor (l : ℝ) (r : ℝ))
  have pos (i : Fin 3) : 0 < J i (Q^2) := by
    fin_cases i
    · simpa [J, mul_assoc] using afterX
    · simpa [J, mul_assoc] using afterY
    · simpa [J, mul_assoc] using afterXY
  obtain ⟨B, bd, all⟩ := exists_rational_common_square J qd pos
  have carry (H : ℚ[X]) (good : 0 < mass ((H.map (Rat.castHom ℝ)) *
      (intervalFactor (l : ℝ) (r : ℝ)*(B.map (Rat.castHom ℝ))^2))) :
      0 < mass ((H.map (Rat.castHom K)) *
        (intervalFactor (l : K) (r : K)*(B.map (Rat.castHom K))^2)) := by
    rw [cast_interval_mass] at good ⊢
    exact Rat.cast_pos.mpr (Rat.cast_pos.mp good)
  have goodX := carry (X : ℚ[X]) (by
    simpa only [J, ite_eq_left (by decide : (0 : Fin 3) = 0), ite_true, ite_false, map_X, weighted_apply, mul_assoc] using all (0 : Fin 3))
  have goodY := carry (1-X : ℚ[X]) (by
    simpa only [J, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left (by decide : (1 : Fin 3) = 1), ite_true, ite_false, weighted_apply, mul_assoc,
      Polynomial.map_sub, Polynomial.map_one, map_X] using all (1 : Fin 3))
  have goodXY := carry (X*(1-X) : ℚ[X]) (by
    simpa only [J, ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1), ite_true, ite_false,
      weighted_apply, mul_assoc, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X]
      using all (2 : Fin 3))
  refine ⟨B.map (Rat.castHom K), natDegree_map_le.trans bd, ?_, ?_, ?_⟩
  · simpa only [map_X] using goodX
  · simpa only [Polynomial.map_sub, Polynomial.map_one, map_X] using goodY
  · simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X] using goodXY

theorem RootBins.threeBetaWitness {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {l r : ℚ} (h : RootBins n (l : ℝ) (r : ℝ)) :
    ThreeBetaIntervalWitness (n-2) (l : K) (r : K) := by
  obtain ⟨a,b,c,d,la,bc,dr,ab,cd⟩ := h
  obtain ⟨F, fnz, fd, orth, u, v, lu, uv, vr, hu, hv⟩ :=
    exists_unit_two_roots_of_bins UnitPolynomialSpacing.downIVT_real la bc dr ab cd
  exact ThreeBetaIntervalWitness.transferFromReal (l := l) (r := r)
    (exists_threeBetaInterval_of_two_roots fnz fd orth lu uv vr hu hv)

end RKCert.ReviewedNative.FiniteGaussianNodalLift
