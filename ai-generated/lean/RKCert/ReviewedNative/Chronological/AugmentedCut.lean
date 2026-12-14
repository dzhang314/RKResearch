module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
import Lean.Elab.Tactic.Omega

public section

/-! # Exact dimension of a cut augmented by a common preimage

The input and output spaces of the primitive may have different sizes.
No independence between the two summands or invertibility is assumed.
-/

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {K : Type*} [Field K]

section

variable {E F P Q : Type*}
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

/-- If B T is the identity modulo S, a preimage modulo S is obtained by
lifting the requested subspace along T and adding the same kernel each time. -/
theorem comap_sup_of_right_inverse_mod (B : E →ₗ[K] F) (T : F →ₗ[K] E)
    (S U : Submodule K F) (res : ∀ y, y - B (T y) ∈ S) :
    (S ⊔ U).comap B = U.map T ⊔ S.comap B := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, y, hy, e⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hx)
    refine Submodule.mem_sup.mpr ⟨T y, ⟨y, hy, rfl⟩, x - T y, ?_, by rw [add_comm, sub_add_cancel]⟩
    rw [Submodule.mem_comap, map_sub, ← e, add_sub_assoc]
    exact S.add_mem hs (res y)
  · refine sup_le ?_ (Submodule.comap_mono le_sup_left)
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.mem_sup.mpr
      ⟨-(y - B (T y)), S.neg_mem (res y), y, hy, by rw [neg_sub, sub_add_cancel]⟩)

/-- Exact cut balance. The output readout p of B uses only the input
readout q. A gap between their dimensions is paid *once*, even when
the off-diagonal image is augmented by all vectors mapped into S. -/
theorem augmented_cut_finrank [FiniteDimensional K E] [FiniteDimensional K P]
    (B : E →ₗ[K] F) (T : F →ₗ[K] E) (S : Submodule K F)
    (p : F →ₗ[K] P) (q : E →ₗ[K] Q)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (locality : ∀ x, q x = 0 → p (B x) = 0)
    (res : ∀ y, y - B (T y) ∈ S) :
    finrank K (((LinearMap.ker p).map T).map q ⊔ (S.comap B).map q : Submodule K Q) + finrank K P =
      finrank K (S.map p) + finrank K Q := by
  let C := ((S.map p).mkQ.comp p).comp B
  have onto : Function.Surjective C := by
    intro z
    obtain ⟨v, rfl⟩ := (S.map p).mkQ_surjective z
    obtain ⟨y, rfl⟩ := hp v
    refine ⟨T y, ?_⟩
    change (S.map p).mkQ (p (B (T y))) = (S.map p).mkQ (p y)
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.mem_map_of_mem (res y)
  have small : LinearMap.ker q ≤ LinearMap.ker C := by
    intro x hx
    change (S.map p).mkQ (p (B x)) = 0
    rw [locality x (LinearMap.mem_ker.mp hx), map_zero]
  have ker : LinearMap.ker C = (LinearMap.ker p).map T ⊔ S.comap B := by
    rw [show C = ((S.map p).mkQ.comp p).comp B from rfl,
      LinearMap.ker_comp, LinearMap.ker_comp, Submodule.ker_mkQ,
      Submodule.comap_map_eq, comap_sup_of_right_inverse_mod B T S _ res]
  rw [← Submodule.map_sup, ← ker]
  have h₀ := (q.domRestrict (LinearMap.ker C)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe small).finrank_eq] at h₀
  have h₁ := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h₁
  have h₂ := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top] at h₂
  have h₃ := (S.map p).finrank_quotient_add_finrank
  omega

end

section

variable {ι κ : Type*}

/-- Restriction to a set of coordinates; on an initial segment this is
the prefix projection. -/
abbrev cutRows (K : Type*) [Field K] (p : ι → Prop) : (ι → K) →ₗ[K] ({i // p i} → K) :=
  LinearMap.funLeft K K Subtype.val

/-- Restricting the input to vectors zero on p, then observing q, gives
the column space of the complementary rectangular block. -/
theorem cutRows_map_ker_eq_range [Fintype ι] (T : Matrix κ ι K)
    (p : ι → Prop) (q : κ → Prop) [DecidablePred p] :
    (((LinearMap.ker (cutRows K p)).map T.mulVecLin).map (cutRows K q)) =
      LinearMap.range (T.toBlock q (fun i => ¬ p i)).mulVecLin := by
  have act (x : ι → K) (hx : x ∈ LinearMap.ker (cutRows K p)) :
      cutRows K q (T.mulVecLin x) =
        (T.toBlock q (fun i => ¬ p i)).mulVecLin (cutRows K (fun i => ¬ p i) x) := by
    funext i
    have z : ∑ j : {j // p j}, T i.val j.val * x j.val = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [show x j.val = 0 from congrFun (LinearMap.mem_ker.mp hx) j, mul_zero]
    have h := Fintype.sum_subtype_add_sum_subtype p (fun j => T i.val j * x j)
    rw [z, zero_add] at h
    exact h.symm
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, (act x hx).symm⟩
  · rintro ⟨w, rfl⟩
    let x (i : ι) := if h : ¬ p i then w ⟨i, h⟩ else 0
    have hx : x ∈ LinearMap.ker (cutRows K p) := by
      apply LinearMap.mem_ker.mpr
      funext i
      simp [cutRows, x, i.property]
    have hw : cutRows K (fun i => ¬ p i) x = w := by
      funext i
      simp [cutRows, x, i.property]
    exact ⟨_, ⟨x, hx, rfl⟩, (act x hx).trans (congrArg _ hw)⟩

/-- Matrix form of the cut equality. For prefixes of lengths a and
a−ε, this is (A) with equality, including empty prefixes and suffixes. -/
theorem augmented_cut_of_support [Fintype ι] [Fintype κ]
    (B : Matrix ι κ K) (T : Matrix κ ι K) (S : Submodule K (ι → K))
    (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (hB : ∀ i j, p i → ¬ q j → B i j = 0)
    (res : ∀ y, y - B.mulVecLin (T.mulVecLin y) ∈ S) :
    finrank K (LinearMap.range (T.toBlock q (fun i => ¬ p i)).mulVecLin ⊔
      (S.comap B.mulVecLin).map (cutRows K q) : Submodule K ({i // q i} → K)) +
      Fintype.card {i // p i} =
        finrank K (S.map (cutRows K p)) + Fintype.card {i // q i} := by
  have h (x : κ → K) (hx : cutRows K q x = 0) : cutRows K p (B.mulVecLin x) = 0 := by
    funext i
    change ∑ j, B i.val j * x j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : q j
    · rw [show x j = 0 from congrFun hx ⟨j, hj⟩, mul_zero]
    · rw [hB _ _ i.property hj, zero_mul]
  have eq := augmented_cut_finrank B.mulVecLin T.mulVecLin S (cutRows K p) (cutRows K q)
    (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective)
    (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective) h res
  rw [cutRows_map_ker_eq_range] at eq
  simpa only [Module.finrank_fintype_fun_eq_card] using eq

end

end RKResearch.Certified.Graded.Chronological
