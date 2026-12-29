module

public import RKCert.ReviewedNative.RowAnnihilator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A finite paid linear relation deletes an explicit stage

Only tree columns through the requested order are identified. The latest
nonzero coefficient is removed, so redirecting its incoming reads to older
physical coordinates preserves strictness. No clock or algebra premise enters.
-/
namespace RKResearch.Certified.Graded
open RKResearch FiniteRootedTree Module Reverse
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}

private def replacement (r : Fin (n+1) → K) (i : Fin (n+1)) (k : Fin n) : K :=
  (-(r i)⁻¹) * r (i.succAbove k)

private theorem compressed_row_sum (r w v : Fin (n+1) → K) (i : Fin (n+1))
    (active : r i ≠ 0) (rel : (∑ j,r j * v j)=0) :
    (∑ k : Fin n,(w (i.succAbove k) + w i * replacement r i k) * v (i.succAbove k))
      = ∑ j,w j * v j := by
  classical
  have rz := rel
  rw [Fin.sum_univ_succAbove _ i] at rz
  have rs : (∑ k : Fin n,r (i.succAbove k)*v (i.succAbove k))=-(r i*v i) := by
    calc
      _ = (r i*v i+∑ k : Fin n,r (i.succAbove k)*v (i.succAbove k))-r i*v i := by ring
      _ = _ := by rw [rz]; ring
  have fill : (∑ k : Fin n,replacement r i k*v (i.succAbove k))=v i := by
    simp_rw [replacement,mul_assoc]
    rw [← Finset.mul_sum,rs]
    simp [active,← mul_assoc]
  calc
    _ = (∑ k : Fin n,w (i.succAbove k)*v (i.succAbove k)) +
           w i * ∑ k : Fin n,replacement r i k*v (i.succAbove k) := by
      simp_rw [add_mul,mul_assoc]
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by
      rw [fill,Fin.sum_univ_succAbove _ i,add_comm]

/-- Redirect a physical stage to earlier coordinates, simultaneously
for every output and every tree in the prefix. The diagonal entries
of retained stages are unchanged. -/
theorem prefix_relation_delete_uniform
    {A : Matrix (Fin (n+1)) (Fin (n+1)) K}
    (lower : ∀ i j, i < j → A i j = 0)
    (r : Fin (n+1) → K) (i : Fin (n+1))
    (active : r i ≠ 0) (latest : ∀ j, i < j → r j = 0)
    (rel : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p → (∑ j, r j * Φ t A j) = 0) :
    ∃ B : Matrix (Fin n) (Fin n) K,
      (∀ j k, j < k → B j k = 0) ∧
      (∀ j, B j j = A (i.succAbove j) (i.succAbove j)) ∧
      (∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p → ∀ j, Φ t B j = Φ t A (i.succAbove j)) ∧
      (∀ b : Fin (n+1) → K, ∃ w : Fin n → K,
        ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p → w ⬝ᵥ Φ t B = b ⬝ᵥ Φ t A) := by
  classical
  let B : Matrix (Fin n) (Fin n) K :=
    fun j k => A (i.succAbove j) (i.succAbove k)+A (i.succAbove j) i*replacement r i k
  have correction (j k : Fin n) (h : j ≤ k) :
      A (i.succAbove j) i*replacement r i k=0 := by
    have ord : i.succAbove j ≤ i.succAbove k := (Fin.succAboveOrderEmb i).monotone h
    by_cases before : i.succAbove j < i
    · rw [lower _ _ before,zero_mul]
    · have after : i < i.succAbove j := lt_of_le_of_ne (le_of_not_gt before) (Fin.ne_succAbove i j)
      rw [replacement,latest _ (after.trans_le ord),mul_zero,mul_zero]
  have same (t : FiniteRootedTree) (ht : (t.order:ℕ)≤p) (j : Fin n) :
      Φ t B j=Φ t A (i.succAbove j) := by
    induction t generalizing j with
    | leaf => rfl
    | butcherProduct u v hu hv =>
      have size : (u.order:ℕ)+(v.order:ℕ)≤p := by
        simpa only [FiniteRootedTree.order,PNat.add_coe] using ht
      have up : (u.order:ℕ)≤p := by omega
      have vp : (v.order:ℕ)≤p := by omega
      simp only [Φ,Pi.mul_apply,hu up,Matrix.mulVec,dotProduct,hv vp]
      congr 1
      exact compressed_row_sum r (A (i.succAbove j)) (Φ v A) i active (rel v vp)
  refine ⟨B,?_,?_,same,fun b => ?_⟩
  · intro j k h
    change A (i.succAbove j) (i.succAbove k)+A (i.succAbove j) i*replacement r i k=0
    rw [lower _ _ (Fin.strictMono_succAbove i h),correction j k h.le,add_zero]
  · intro j
    change A (i.succAbove j) (i.succAbove j)+A (i.succAbove j) i*replacement r i j=_
    rw [correction j j le_rfl,add_zero]
  · let w : Fin n → K := fun k => b (i.succAbove k)+b i*replacement r i k
    refine ⟨w,fun t ht => ?_⟩
    simp only [dotProduct,same t ht]
    exact compressed_row_sum r b (Φ t A) i active (rel t ht)

/-- The ordinary explicit-order deletion is a special case of the
uniform finite-prefix theorem. -/
theorem finite_tree_relation_delete
    {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b : Fin (n+1) → K}
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (r : Fin (n+1) → K) (i : Fin (n+1))
    (active : r i≠0) (latest : ∀ j, i < j → r j=0)
    (rel : ∀ t : FiniteRootedTree,(t.order:ℕ)≤p → (∑ j,r j * Φ t A j)=0) :
    ∃ B : Matrix (Fin n) (Fin n) K, ∃ w : Fin n → K,
      (∀ i j,i≤j→B i j=0) ∧ HasOrder p B w := by
  obtain ⟨B,hB,hdiag,_,hout⟩ := prefix_relation_delete_uniform
    (fun i j h => strict i j h.le) r i active latest rel
  obtain ⟨w,hw⟩ := hout b
  refine ⟨B,w,?_,fun t ht => ?_⟩
  · intro j k h
    rcases lt_or_eq_of_le h with h'|rfl
    · exact hB _ _ h'
    · rw [hdiag,strict _ _ le_rfl]
  · change (t.factorial:K)*(w ⬝ᵥ Φ t B)=1
    rw [hw t ht]
    exact ho t ht

/-- A proper true tree space on grades through p−1 gives one strict
stage deletion, for arbitrary fields and the ordinary rooted predicate. -/
theorem finite_tree_rank_delete
    {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b : Fin (n+1) → K}
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (small : finrank K (treeSpace A (p-1)) < n+1) :
    ∃ B : Matrix (Fin n) (Fin n) K, ∃ w : Fin n → K,
      (∀ i j,i≤j→B i j=0) ∧ HasOrder p B w := by
  classical
  let V := treeSpace A (p-1)
  have ranks := finrank_annih V
  rw [Fintype.card_fin] at ranks
  have rpos : 0 < finrank K (annih V) := by
    change finrank K V < n+1 at small
    omega
  obtain ⟨r,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp rpos
  let T := (Finset.univ : Finset (Fin (n+1))).filter fun j => r.1 j≠0
  have ne : T.Nonempty := by
    by_contra none
    apply nz
    apply Subtype.ext
    funext j
    by_contra bad
    exact none ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,bad⟩⟩
  let i := T.max' ne
  have active : r.1 i≠0 := (Finset.mem_filter.mp (T.max'_mem ne)).2
  have latest : ∀ j, i < j → r.1 j=0 := by
    intro j ji
    by_contra bad
    exact (not_le_of_gt ji) (T.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,bad⟩))
  apply finite_tree_relation_delete strict ho r.1 i active latest
  intro t ht
  simpa only [row_apply,dotProduct] using (mem_annih.mp r.2 _ (Φ_mem_treeSpace A t (by omega)))

#print axioms finite_tree_relation_delete
#print axioms finite_tree_rank_delete
end
end RKResearch.Certified.Graded
