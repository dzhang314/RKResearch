module

public import RKCert.NearOrder.ExactSpineWindow

@[expose] public section

/-! A finite rooted-tree coordinate system on explicit tableaux with a unit
full-chain coefficient. This file proves the extraction identity and the
arbitrary commutative-ring uniqueness theorem. -/

namespace RKCert.NearOrder
open RKCert.Paired
open Module
open scoped BigOperators

section Reconstruction
variable {R : Type*} [CommRing R] {s : ℕ}

/-- Rooted sum of the chains with i and j edges. -/
def chainPair (i j : ℕ) : Tree :=
  match i with
  | 0 => Tree.chain j
  | i+1 => .attach (Tree.chain i) (Tree.chain j)

@[simp] theorem order_chainPair (i j : ℕ) :
    (chainPair i j).order = i+j+1 := by
  cases i with
  | zero => simp [chainPair]
  | succ i => simp [chainPair, Tree.order]; omega

/-- The one-fork tree whose weight extracts the j-th chain column at stage i. -/
def coordinateTree (s i j : ℕ) : Tree :=
  extendSpine (s-1-i) (chainPair i j)

@[simp] theorem order_coordinateTree {s i j : ℕ} (hi : i<s) :
    (coordinateTree s i j).order = s+j := by
  simp [coordinateTree]; omega

/-- The (unnormalized) chain weights are defined without factorial division. -/
def chainColumn (A : Fin s → Fin s → R) (j : ℕ) : Vec R s :=
  ((mat A : Module.End R (Vec R s))^j) 1

@[simp] theorem stageWeight_chainColumn (A : Fin s → Fin s → R) (j : ℕ) :
    stageWeight A (Tree.chain j)=chainColumn A j := stageWeight_chain_lin A j

theorem chainColumn_from {A : Fin s → Fin s → R} (ha : StrictLower A) (j : ℕ) :
    ColumnFrom (chainColumn A j) j := by
  simpa only [chainColumn, Nat.zero_add] using
    (mat_pow_from (v:=(1:Vec R s)) (k:=0) ha (by intro i hi; omega) j)

theorem chainColumn_succ (A : Fin s → Fin s → R) (j : ℕ) :
    mat A (chainColumn A j)=chainColumn A (j+1) := by
  unfold chainColumn
  rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]

theorem stageWeight_chainPair (A : Fin s → Fin s → R) (i j : ℕ) :
    stageWeight A (chainPair i j) = chainColumn A i * chainColumn A j := by
  cases i with
  | zero => simp [chainPair, chainColumn]
  | succ i =>
    ext k
    simp only [chainPair, stageWeight, Pi.mul_apply, ← stageWeight_chainColumn,
      stageWeight_chain_succ]

/-- Unscaled reverse row terminating exactly at the indicated stage. -/
def coordinateRow (A : Fin s → Fin s → R) (b : Vec R s) (i : Fin s) : Vec R s :=
  ((transposeLin A : Module.End R (Vec R s))^(s-1-i.val)) b

theorem coordinateRow_through {A : Fin s → Fin s → R} (ha : StrictLower A)
    (b : Vec R s) (i : Fin s) : RowThrough (coordinateRow A b i) i.val := by
  intro j hj
  exact transpose_pow_zero_at_late ha b (s-1-i.val) j (by have := i.isLt; omega)

theorem coordinateRow_tall (A : Fin s → Fin s → R) (b : Vec R s) (i : Fin s) :
    row (coordinateRow A b i) (chainColumn A i.val) = weight A b (Tree.chain (s-1)) := by
  rw [coordinateRow, row_flip_transpose_pow, chainColumn, matPow_comp,
    show s-1-i.val+i.val=s-1 by have := i.isLt; omega, ← stageWeight_chain_lin]
  rfl

/-- Unconditional support extraction: there is just one physical stage in
the intersection of the forward and reverse chain supports. -/
theorem weight_coordinateTree {A : Fin s → Fin s → R} (ha : StrictLower A)
    (b : Vec R s) (i : Fin s) (j : ℕ) :
    weight A b (coordinateTree s i.val j) =
      weight A b (Tree.chain (s-1)) * chainColumn A j i := by
  have hcol := chainColumn_from ha i.val
  have hrow := coordinateRow_through ha b i
  have hprod : ColumnFrom (chainColumn A i.val * chainColumn A j) i.val := by
    intro k hk
    simp [Pi.mul_apply, hcol k hk]
  calc
    _ = row (coordinateRow A b i) (chainColumn A i.val * chainColumn A j) := by
      rw [coordinateRow, row_flip_transpose_pow]
      change row b (stageWeight A (coordinateTree s i.val j)) = _
      rw [coordinateTree, stageWeight_extendSpine, stageWeight_chainPair]
    _ = coordinateRow A b i i * (chainColumn A i.val i * chainColumn A j i) := by
      rw [row_at_single hrow hprod, Pi.mul_apply]
    _ = row (coordinateRow A b i) (chainColumn A i.val) * chainColumn A j i := by
      rw [row_at_single hrow hcol, mul_assoc]
    _ = _ := by rw [coordinateRow_tall]

/-- Every diagonal chain coefficient is a unit, without a determinant or
field hypothesis. -/
theorem chainColumn_diag_unit {A : Fin s → Fin s → R} (ha : StrictLower A)
    {b : Vec R s} (hu : IsUnit (weight A b (Tree.chain (s-1)))) (i : Fin s) :
    IsUnit (chainColumn A i.val i) := by
  have h := coordinateRow_tall A b i
  rw [row_at_single (coordinateRow_through ha b i) (chainColumn_from ha i.val)] at h
  exact isUnit_of_mul_isUnit_right (h.symm ▸ hu)

/-- A row is determined by its values on the chain columns; the proof picks
the last differing coefficient and uses a single unit coordinate. -/
theorem row_eq_of_chain_values {A : Fin s → Fin s → R} (ha : StrictLower A)
    {b u v : Vec R s} (hu : IsUnit (weight A b (Tree.chain (s-1))))
    (hval : ∀ i : Fin s, row u (chainColumn A i.val)=row v (chainColumn A i.val)) :
    u=v := by
  classical
  by_contra hne
  let S : Finset (Fin s) := Finset.univ.filter (fun i => u i ≠ v i)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := S.max' hs
  have hi : i ∈ S := Finset.max'_mem S hs
  have hw : RowThrough (u-v) i.val := by
    intro j hj
    have he : u j = v j := by
      by_contra hn
      have hjm : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
      have hle : j ≤ i := Finset.le_max' S j hjm
      exact (not_le_of_gt (show i<j from hj)) hle
    simp [Pi.sub_apply,he]
  have hz : row (u-v) (chainColumn A i.val)=0 := by
    simp only [row_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hval i)
  rw [row_at_single hw (chainColumn_from ha i.val), mul_comm] at hz
  have he := sub_eq_zero.mp (unit_cancel_zero (chainColumn_diag_unit ha hu i) hz)
  exact (Finset.mem_filter.mp hi).2 he

/-- The selected chains and one-fork trees suffice. The leading chain
coefficient need only be a unit in the commutative coefficient ring. -/
theorem explicit_eq_of_chain_coordinates {A A' : Fin s → Fin s → R} {b b' : Vec R s}
    (ha : StrictLower A) (ha' : StrictLower A') (hs : 1≤s)
    (hu : IsUnit (weight A b (Tree.chain (s-1))))
    (hc : ∀ j<s, weight A b (Tree.chain j)=weight A' b' (Tree.chain j))
    (hf : ∀ (i : Fin s) (j : ℕ), 0 < j → j ≤ i.val →
      weight A b (coordinateTree s i.val j)=weight A' b' (coordinateTree s i.val j)) :
    A=A' ∧ b=b' := by
  have htall := hc (s-1) (by omega)
  have hcol (j : ℕ) : chainColumn A j=chainColumn A' j := by
    by_cases h0 : j=0
    · subst j
      simp [chainColumn]
    ext i
    by_cases hj : j ≤ i.val
    · have h := hf i j (by omega) hj
      rw [weight_coordinateTree ha, weight_coordinateTree ha', ← htall] at h
      exact hu.mul_left_cancel h
    · rw [chainColumn_from ha j i (by omega), chainColumn_from ha' j i (by omega)]
  constructor
  · funext i
    apply row_eq_of_chain_values ha hu
    intro j
    calc
      row (A i) (chainColumn A j.val) = chainColumn A (j.val+1) i := by
        rw [← chainColumn_succ]; rfl
      _ = chainColumn A' (j.val+1) i := by rw [hcol]
      _ = row (A' i) (chainColumn A' j.val) := by
        rw [← chainColumn_succ]; rfl
      _ = row (A' i) (chainColumn A j.val) := by rw [hcol]
  · apply row_eq_of_chain_values ha hu
    intro j
    calc
      row b (chainColumn A j.val) = weight A b (Tree.chain j.val) := by
        rw [← stageWeight_chainColumn]; rfl
      _ = weight A' b' (Tree.chain j.val) := hc _ j.isLt
      _ = row b' (chainColumn A' j.val) := by
        rw [← stageWeight_chainColumn]; rfl
      _ = row b' (chainColumn A j.val) := by rw [hcol]

/-- Full elementary-weight equality through grade 2s−1 has the same
consequence, separately from any classical order condition. -/
theorem explicit_eq_of_weights_through_twice_stages {A A' : Fin s → Fin s → R}
    {b b' : Vec R s} (ha : StrictLower A) (ha' : StrictLower A') (hs : 1≤s)
    (hu : IsUnit (weight A b (Tree.chain (s-1))))
    (hw : ∀ t : Tree, t.order≤2*s-1 → weight A b t=weight A' b' t) :
    A=A' ∧ b=b' := by
  apply explicit_eq_of_chain_coordinates ha ha' hs hu
  · intro j hj
    apply hw
    simp only [Tree.order_chain]; omega
  · intro i j hpos hj
    apply hw
    rw [order_coordinateTree i.isLt]
    have := i.isLt
    omega

end Reconstruction
end RKCert.NearOrder
