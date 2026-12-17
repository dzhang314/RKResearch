module

public import RKCert.ReviewedNative.Chronological.Compression
public import RKCert.ReviewedNative.ACWordReverseFlag
public import RKCert.ReviewedNative.ACWordSeparation
public import RKCert.ReviewedNative.ChangeCoefficients

import RKCert.ReviewedNative.GradedSeparation
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open RKResearch FiniteRootedTree Reverse Module
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Shifted Hilbert moments keep all positive clock columns independent
after normalization and justify one chronological scan. -/
private theorem clock_scan_of_shifted_moments {s p q : ℕ}
    (U : Submodule K (Stages K (s+1))) (T : Stages K (s+1) →ₗ[K] Stages K (s+1))
    (E : Fin (q+1) → Stages K (s+1)) (probe : Fin (q+1) → Stages K (s+1) →ₗ[K] K)
    (weak : WeakCausal T) (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0)
    (pay : 2*(q+1) ≤ p) (zero : ∀ i, U ≤ (probe i).ker)
    (cells : ∀ i j, probe i (E j) = 1/((i.val+j.val+2 : ℕ) : K)) :
    Nonempty (WeakRowCompression (fun j => normalize U (E j)) ((normalize U).comp T)) := by
  let P (j : Fin (q+1)) := normalize U (E j)
  have sep : Function.Injective (Fintype.linearCombination K P) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a az
    let v := ∑ j, a j • E j
    have eq : normalize U v = 0 := by
      simpa only [Fintype.linearCombination_apply,v,map_sum,map_smul,P] using az
    have mem : v ∈ U := (normalize_ker U) ▸ LinearMap.mem_ker.mpr eq
    apply _root_.funext
    apply moments_detect_of_units units (d:=2) (by decide) (by omega)
      (fun i j => by have := i.isLt; have := j.isLt; omega) a
    intro i
    have hz : probe i v = 0 := zero i mem
    simpa only [v,map_sum,map_smul,smul_eq_mul,cells,mul_one_div] using hz
  exact weakRowCompression_exists P _ (normalize_comp_weak U weak) sep

/-- Scan the positive reflected scalar powers modulo an actual space
annihilating the opposite original word columns through degree `q`.
The Hilbert cells come from original quadrature for powers of `1-c`;
neither normalized reflected clocks nor reflected order are premises. -/
theorem reflected_positive_scan_of_word_annihilator {s p q : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    {U : Submodule K (Fin (s+1) → K)}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b)
    (momentPay : 2*(q+1) ≤ p) (opposite : U ≤ annih (acWordSpace A q)) :
    let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
    let T := ρ.comp ((mat A.transpose).comp ρ)
    let x := ρ (reflectedClock A)
    let h (j : ℕ) := ρ (reflectedStageWeight A b j)
    (∀ j, h (j+1) = x*h j) ∧ WeakCausal T ∧ Nonempty (WeakRowCompression (d:=q)
      (fun j => normalize (U.map ρ) (h (j.val+1))) ((normalize (U.map ρ)).comp T)) := by
  let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
  let T := ρ.comp ((mat A.transpose).comp ρ)
  let x := ρ (reflectedClock A)
  let h (j : ℕ) := ρ (reflectedStageWeight A b j)
  have inv (v : Stages K (s+1)) : ρ (ρ v) = v := by
    funext i
    change v i.rev.rev = v i
    rw [Fin.rev_rev]
  have weak : WeakCausal T := by
    intro i v hv
    change (A.transpose *ᵥ ρ v) i.rev = 0
    rw [Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases L : j < i.rev
    · have entry : A.transpose i.rev j = 0 := ha L
      rw [entry,zero_mul]
    · have hj : j.rev ≤ i := Fin.rev_le_iff.mpr (le_of_not_gt L)
      change A.transpose i.rev j*v j.rev = 0
      rw [hv _ hj,mul_zero]
  have clock (j : ℕ) : h (j+1) = x*h j := by
    funext i
    change b i.rev*(reflectedClock A i.rev)^(j+1) =
        reflectedClock A i.rev*(b i.rev*(reflectedClock A i.rev)^j)
    rw [pow_succ']
    ring
  refine ⟨clock,weak,?_⟩
  let test (i : Fin (q+1)) := (row (reflectedClock A ^ i.val)).comp ρ
  have units (j : ℕ) (pos : 0 < j) (pay : j ≤ p) : (j : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos pay).ne_zero
  have power (k : ℕ) : reflectedClock A ^ k ∈ acWordSpace A k := by
    induction k with
    | zero => simpa using Φ_mem_acWordSpace A (j:=0) ACWordTree.leaf (by decide)
    | succ k ih =>
      rw [pow_succ']
      exact one_sub_diag_acWordSpace A k ih
  have zero (i : Fin (q+1)) : (U.map ρ) ≤ (test i).ker := by
    rintro _ ⟨v,hv,rfl⟩
    rw [LinearMap.mem_ker]
    change row (reflectedClock A ^ i.val) (ρ (ρ v)) = 0
    rw [inv,row_apply,dotProduct_comm,←row_apply]
    exact mem_annih.mp (annih_antitone (acWordSpace_mono A (Nat.le_of_lt_succ i.isLt)) (opposite hv))
      _ (power i.val)
  have cells (i j : Fin (q+1)) : test i (h (j.val+1)) =
      1/((i.val+j.val+2 : ℕ) : K) := by
    apply (eq_div_iff (units _ (by omega) (by have := i.isLt; have := j.isLt; omega))).mpr
    have same : test i (h (j.val+1)) = reflectedProbe A b 0 (i.val+(j.val+1)) 1 := by
      change row (reflectedClock A ^ i.val) (ρ (ρ (reflectedStageWeight A b (j.val+1)))) = _
      rw [inv]
      simp only [reflectedStageWeight,reflectedProbe,row_apply,dotProduct,Pi.pow_apply,
        Pi.one_apply,pow_zero,mul_one,pow_add]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [same,mul_comm]
    exact ho.reflected_power_mass (i.val+(j.val+1)) (by have := i.isLt; have := j.isLt; omega)
  exact clock_scan_of_shifted_moments (U.map ρ) T (fun j => h (j.val+1)) test weak units
    momentPay zero cells

/-- The reflected positive powers retain independence after cleanup.
The grade index is one below the physical forward grade. -/
theorem reflected_word_scan_and_transport {s p q g : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (momentPay : 2*(q+1) ≤ p) (defectPay : g+q+2 ≤ p) :
    let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
    let F (j : ℕ) := (primitiveBack A b j).map ρ
    let T := ρ.comp ((mat A.transpose).comp ρ)
    let x := ρ (reflectedClock A)
    let h (j : ℕ) := ρ (reflectedStageWeight A b j)
    (∀ j, finrank K (F j) = finrank K (primitiveBack A b j)) ∧
    (∀ j, F j ≤ F (j+1) ∧ F j ≤ (F (j+1)).comap T ∧ F j ≤ (F (j+1)).comap (diag x)) ∧
    (∀ j, h (j+1) = x*h j) ∧
    (∀ j, ((j+1 : ℕ) : K) • T (h j)-h (j+1) ∈ F j) ∧
    WeakCausal T ∧ Nonempty (WeakRowCompression (d:=q)
      (fun j => normalize (F g) (h (j.val+1))) ((normalize (F g)).comp T)) := by
  let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
  let F (j : ℕ) := (primitiveBack A b j).map ρ
  let T := ρ.comp ((mat A.transpose).comp ρ)
  let x := ρ (reflectedClock A)
  let h (j : ℕ) := ρ (reflectedStageWeight A b j)
  have inv (v : Stages K (s+1)) : ρ (ρ v) = v := by
    funext i
    change v i.rev.rev = v i
    rw [Fin.rev_rev]
  have inj : Function.Injective ρ := Function.LeftInverse.injective inv
  have comm (v : Stages K (s+1)) : T (ρ v) = ρ (mat A.transpose v) := by
    simp only [T,LinearMap.comp_apply,inv]
  obtain ⟨clock,weak,scan⟩ := reflected_positive_scan_of_word_annihilator ha ho momentPay
    (primitiveBack_acWord_annih ho q g (by omega))
  refine ⟨?_,?_,clock,?_,weak,scan⟩
  · intro j
    exact (Submodule.equivMapOfInjective ρ inj _).finrank_eq.symm
  · intro j
    refine ⟨Submodule.map_mono (adjointFlag_le_succ (monomialCredit A b) j), ?_, ?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨mat A.transpose v,
        Submodule.map_le_iff_le_comap.mp (adjointFlag_transpose (monomialCredit A b) j) hv,
        (comm v).symm⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨diag (reflectedClock A) v,
        Submodule.map_le_iff_le_comap.mp (adjointFlag_clock (monomialCredit A b) j) hv,rfl⟩
  · intro j
    have seed : reflectedStageRow A b j ∈ primitiveBack A b j := by
      cases j with
      | zero => exact Submodule.mem_span_singleton_self _
      | succ j =>
        exact adjointFlag_credit (monomialCredit A b) j (monomial_mem_credit j (j+1) le_rfl)
    change ((j+1 : ℕ) : K) • T (ρ (reflectedStageWeight A b j)) -
      ρ (reflectedStageWeight A b (j+1)) ∈ F j
    rw [comm,←map_smul,←map_sub]
    exact Submodule.mem_map_of_mem seed

/-- Reverse the physical rows, not the grades: reflected grade j+1
is primitiveBack j. All six positive weighted clock powers survive
cleanup, and a single weakly causal scan retains their rank. -/
theorem reflected_word_six_scan_and_transport {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p) :
    let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
    let F (j : ℕ) := (primitiveBack A b j).map ρ
    let T := ρ.comp ((mat A.transpose).comp ρ)
    let x := ρ (reflectedClock A)
    let h (j : ℕ) := ρ (reflectedStageWeight A b j)
    (∀ j, finrank K (F j) = finrank K (primitiveBack A b j)) ∧
    (∀ j, F j ≤ F (j+1) ∧ F j ≤ (F (j+1)).comap T ∧ F j ≤ (F (j+1)).comap (diag x)) ∧
    (∀ j, h (j+1) = x*h j) ∧
    (∀ j, ((j+1 : ℕ) : K) • T (h j)-h (j+1) ∈ F j) ∧
    WeakCausal T ∧ Nonempty (WeakRowCompression (d:=5)
      (fun j => normalize (F 5) (h (j.val+1))) ((normalize (F 5)).comp T)) :=
  reflected_word_scan_and_transport (q:=5) (g:=5) ha ho (by omega) (by omega)

/-- The forward positive clock scan uses the same shifted Hilbert
kernel and agrees with the actual chronological normalization. -/
theorem forward_word_positive_scan {s p q g : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b)
    (momentPay : 2*(q+1) ≤ p) (defectPay : g+q+1 ≤ p) :
    Nonempty (WeakRowCompression (d:=q)
      (fun j => normalize (acWordZeroSpace A g) (nodes A ^ (j.val+1)))
      ((normalize (acWordZeroSpace A g)).comp (mat A))) := by
  have weak : WeakCausal (mat A) := by
    intro i v h
    change (A *ᵥ v) i = 0
    rw [lowerTriangular_mulVec_pivot ha i v (fun k hk => h k hk.le),h _ le_rfl,mul_zero]
  have units (j : ℕ) (pos : 0 < j) (pay : j ≤ p) : (j : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos pay).ne_zero
  refine clock_scan_of_shifted_moments (acWordZeroSpace A g) (mat A)
    (fun j => nodes A ^ (j.val+1)) (fun i => probe A b i.val) weak units momentPay ?_ ?_
  · intro i
    exact ho.zeroSpace_le_probe_ker (by have := i.isLt; omega)
  · intro i j
    apply (eq_div_iff (units _ (by omega) (by have := i.isLt; have := j.isLt; omega))).mpr
    rw [mul_comm]
    let k := i.val+(j.val+1)
    have mass := ho.hasQuadratureOrder k (by dsimp only [k]; have := i.isLt; have := j.isLt; omega)
    have bound : k+1 = i.val+j.val+2 := by dsimp only [k]; omega
    change ((k+1 : ℕ) : K)*(b ⬝ᵥ (nodes A ^ k)) = 1 at mass
    rw [bound] at mass
    simpa only [k,probe,row_apply,dotProduct,Pi.pow_apply,pow_add,Pi.mul_apply,mul_assoc,Nat.add_assoc] using mass

end RKResearch.Certified.Graded.Chronological
