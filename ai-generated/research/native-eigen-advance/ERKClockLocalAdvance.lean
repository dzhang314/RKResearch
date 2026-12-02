module

public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.RowAnnihilator

@[expose] public section

/-! # A localized top-grade residual must see a unary advance -/
namespace RKResearch.Certified.Graded
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {q : ℕ}

private theorem row_eq_if_same_at_clock {r v w : ι → K} (x : K)
    (localAt : ∀ i, r i≠0 → nodes A i=x)
    (agree : ∀ i, nodes A i=x → v i=w i) : row r v=row r w := by
  classical
  simp only [row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases z : r i=0
  · simp only [z,zero_mul]
  · rw [agree i (localAt i z)]

private theorem phi_two_is_clock (t : FiniteRootedTree) (two : (t.order : ℕ)=2) :
    Φ t A=nodes A := by
  cases t with
  | leaf => simp [FiniteRootedTree.order] at two
  | butcherProduct a b =>
    have sz : (a.order : ℕ)+(b.order : ℕ)=2 := by
      simpa only [FiniteRootedTree.order,PNat.add_coe] using two
    have aa := (coe_order_eq_one_iff_leaf a).mp (show (a.order : ℕ)=1 by
      have := a.order.pos
      have := b.order.pos
      omega)
    have bb := (coe_order_eq_one_iff_leaf b).mp (show (b.order : ℕ)=1 by
      have := a.order.pos
      have := b.order.pos
      omega)
    subst a
    subst b
    simp [Φ]

/-- A top rooted profile with a nonunary root cannot read the
localized residual. Its two rooted-sum factors either lift to the
lower same-fibre grade or one factor is the clock itself. -/
theorem clock_local_nonunary_top_zero
    (enough : 2≤q) {r : ι → K} (x : K)
    (localAt : ∀ i, r i≠0 → nodes A i=x)
    (paid : r∈annih (treeSpace A (2*q-2)))
    (lift : ∀ v ∈ treeSpace A (2*q-3), ∃ w ∈ treeSpace A (q-1),
      ∀ i, nodes A i=x → w i=v i)
    (t u : FiniteRootedTree) (nonleaf : t≠.leaf)
    (size : ((t ◂ u).order : ℕ) ≤ 2*q) :
    row r (Φ (t ◂ u) A)=0 := by
  have total : (t.order : ℕ)+(u.order : ℕ) ≤ 2*q := by
    simpa only [FiniteRootedTree.order,PNat.add_coe] using size
  have tpos := t.order.pos
  have upos := u.order.pos
  have tmin : 2≤(t.order : ℕ) := by
    by_contra! h
    exact nonleaf ((coe_order_eq_one_iff_leaf t).mp (by omega))
  let z := Φ t A
  let w := Φ (.leaf ◂ u) A
  have prod : Φ (t ◂ u) A=z*w := by simp [z,w,Φ]
  have wsize : ((.leaf ◂ u).order : ℕ)=(u.order : ℕ)+1 := by
    simp only [FiniteRootedTree.order,PNat.add_coe,PNat.one_coe,add_comm]
  rw [prod]
  by_cases wideT : (t.order : ℕ)=2*q-1
  · have ule := (coe_order_eq_one_iff_leaf u).mp (show (u.order : ℕ)=1 by omega)
    have clock : w=nodes A := by simp [w,ule,Φ]
    have zpay : row r z=0 := mem_annih.mp paid _ (Φ_mem_treeSpace A t (by omega))
    have eq := row_eq_if_same_at_clock x localAt (v:=z*w) (w:=x • z) (by
      intro i hi
      simp only [clock,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hi,mul_comm])
    rw [eq,map_smul,zpay,smul_zero]
  · by_cases wideU : (u.order : ℕ)=2*q-2
    · have zClock : z=nodes A := phi_two_is_clock t (by omega)
      have wpay : row r w=0 := mem_annih.mp paid _
        (Φ_mem_treeSpace A (.leaf ◂ u) (by rw [wsize]; omega))
      have eq := row_eq_if_same_at_clock x localAt (v:=z*w) (w:=x • w) (by
        intro i hi
        simp only [zClock,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hi])
      rw [eq,map_smul,wpay,smul_zero]
    · have zmem : z∈treeSpace A (2*q-3) := Φ_mem_treeSpace A t (by omega)
      have wmem : w∈treeSpace A (2*q-3) :=
        Φ_mem_treeSpace A (.leaf ◂ u) (by rw [wsize]; omega)
      obtain ⟨a,ha,ra⟩ := lift z zmem
      obtain ⟨b,hb,rb⟩ := lift w wmem
      have eq := row_eq_if_same_at_clock x localAt (v:=z*w) (w:=a*b) (by
        intro i hi
        simp only [Pi.mul_apply,ra i hi,rb i hi])
      rw [eq]
      have prodmem := treeSpace_mul ha hb
      exact mem_annih.mp paid _ (treeSpace_mono A (by omega) prodmem)

/-- With a full top span and the displayed lower-fibre lifts, a
nonzero localized residual really advances under the transpose.
No triangularity, separation, or ordinary order is assumed here. -/
theorem clock_local_top_advance_ne_zero
    (enough : 2≤q) {r : ι → K} (nonzero : r≠0) (x : K)
    (localAt : ∀ i, r i≠0 → nodes A i=x)
    (paid : r∈annih (treeSpace A (2*q-2)))
    (lift : ∀ v ∈ treeSpace A (2*q-3), ∃ w ∈ treeSpace A (q-1),
      ∀ i, nodes A i=x → w i=v i)
    (full : treeSpace A (2*q-1)=⊤) : mat A.transpose r≠0 := by
  intro advancesZero
  have high : treeSpace A (2*q-1) ≤ (row r).ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨t,ht,rfl⟩
    change row r (Φ t A)=0
    cases t with
    | leaf =>
      exact mem_annih.mp paid _ (Φ_mem_treeSpace A .leaf (by
        change 1≤2*q-2+1
        omega))
    | butcherProduct u t =>
      by_cases isleaf : u=.leaf
      · subst u
        have un : Φ (.leaf ◂ t) A=mat A (Φ t A) := by simp [Φ]
        rw [un,←row_mat_transpose,advancesZero]
        simp
      · apply clock_local_nonunary_top_zero enough x localAt paid lift u t isleaf
        omega
  have zero : r=0 := by
    funext i
    have ci : coordinate (K:=K) i∈treeSpace A (2*q-1) := by rw [full]; exact trivial
    have h : row r (coordinate (K:=K) i)=0 := high ci
    simpa only [row_coordinate,Pi.zero_apply] using h
  exact nonzero zero

#print axioms clock_local_nonunary_top_zero
#print axioms clock_local_top_advance_ne_zero

end
end RKResearch.Certified.Graded
