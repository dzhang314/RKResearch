module

public import RKCert.ReviewedNative.Chronological.Compression
public import RKCert.ReviewedNative.ACWordReverseFlag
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
      (fun j => normalize (F 5) (h (j.val+1))) ((normalize (F 5)).comp T)) := by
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
  refine ⟨?_,?_,?_,?_,weak,?_⟩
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
    funext i
    change b i.rev*(reflectedClock A i.rev)^(j+1) =
        reflectedClock A i.rev*(b i.rev*(reflectedClock A i.rev)^j)
    rw [pow_succ']
    ring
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
  · let E (j : Fin 6) := reflectedStageWeight A b (j.val+1)
    let P (j : Fin 6) := normalize (F 5) (ρ (E j))
    have units (j : ℕ) (pos : 0 < j) (paid : j ≤ p) : (j : K) ≠ 0 :=
      (ho.hasQuadratureOrder.isUnit pos paid).ne_zero
    have sep : Function.Injective (Fintype.linearCombination K P) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro a zero
      let w := ∑ j, a j • E j
      have eq : normalize (F 5) (ρ w) = 0 := by
        simpa only [Fintype.linearCombination_apply,w,map_sum,map_smul,P] using zero
      have mem : ρ w ∈ F 5 := (normalize_ker (F 5)) ▸ LinearMap.mem_ker.mpr eq
      obtain ⟨v,hv,hv'⟩ := mem
      have hw : w ∈ primitiveBack A b 5 := inj hv' ▸ hv
      have power (k : ℕ) : reflectedClock A ^ k ∈ acWordSpace A k := by
        induction k with
        | zero => simpa using Φ_mem_acWordSpace A (j:=0) ACWordTree.leaf (by decide)
        | succ k ih =>
          rw [pow_succ']
          exact one_sub_diag_acWordSpace A k ih
      have cell (i j : Fin 6) : row (reflectedClock A ^ i.val) (E j) =
          1/((i.val+j.val+2 : ℕ) : K) := by
        apply (eq_div_iff (units _ (by omega) (by have := i.isLt; have := j.isLt; omega))).mpr
        have same : row (reflectedClock A ^ i.val) (E j) =
            reflectedProbe A b 0 (i.val+(j.val+1)) 1 := by
          simp only [E,reflectedStageWeight,reflectedProbe,row_apply,dotProduct,Pi.pow_apply,
            Pi.one_apply,pow_zero,mul_one,pow_add]
          apply Finset.sum_congr rfl
          intro l _
          ring
        rw [same,mul_comm]
        have mass := ho.reflected_power_mass (i.val+(j.val+1)) (by have := i.isLt; have := j.isLt; omega)
        exact mass
      apply _root_.funext
      apply moments_detect_of_units units (d:=2) (by decide) (by omega)
        (fun i j => by have := i.isLt; have := j.isLt; omega) a
      intro i
      have hz := mem_annih.mp (primitiveBack_acWord_annih ho i.val 5 (by have := i.isLt; omega) hw)
        _ (power i.val)
      have real : row (reflectedClock A ^ i.val) w = 0 := by
        rw [row_apply,dotProduct_comm,←row_apply]
        exact hz
      simpa only [w,map_sum,map_smul,smul_eq_mul,cell,mul_one_div] using real
    exact weakRowCompression_exists P _ (normalize_comp_weak (F 5) weak) sep

end RKResearch.Certified.Graded.Chronological
