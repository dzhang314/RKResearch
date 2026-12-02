module

public import ERKFiniteRowEditNext
public import RKCert.ReviewedNative.EndpointAdjoint

@[expose] public section

/-! # A b-live literal unit terminal can absorb the first residual -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}

/-- The edit uses only the actual literal last row; it does not
rearrange stages or alter an ordinary weight. -/
def literalLastFirstSeedAbsorb
    (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (b : Fin (s+1) → K) :
    Matrix (Fin (s+1)) (Fin (s+1)) K :=
  A - Matrix.vecMulVec ((b (Fin.last s))⁻¹ • coordinate (Fin.last s)) (firstSeed A b)

private theorem first_seed_pointwise
    (T : Matrix (Fin (s+1)) (Fin (s+1)) K) :
    firstSeed T b = T.transpose *ᵥ b - diag (reflectedClock T) b := by
  have w₀ : reflectedStageWeight T b 0 = b := by funext i; simp [reflectedStageWeight]
  have w₁ : reflectedStageWeight T b 1 = diag (reflectedClock T) b := by
    funext i
    simp [reflectedStageWeight,mul_comm]
  change ((0+1:ℕ):K) • (T.transpose *ᵥ reflectedStageWeight T b 0) -
      reflectedStageWeight T b (0+1) = _
  rw [Nat.zero_add,Nat.cast_one,one_smul,w₀,w₁]

/-- Local assertion at a literal terminal. If it is physically live
and at clock one, a single strict update genuinely aligns an order-p
tableau and preserves its clocks and all paid rooted numerical profiles. -/
theorem strict_literal_last_seed_absorption
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder p A b) (atLeast : 2 ≤ p)
    (live : b (Fin.last s)≠0) (unit : nodes A (Fin.last s)=1) :
    let B := literalLastFirstSeedAbsorb A b
    (∀ i j, i ≤ j → B i j=0) ∧ nodes B=nodes A ∧
    (∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p → Φ t B=Φ t A) ∧
    HasOrder p B b ∧ firstSeed B b=0 := by
  classical
  let τ : Fin (s+1) := Fin.last s
  let u : Fin (s+1) → K := (b τ)⁻¹ • coordinate τ
  let r := firstSeed A b
  let B := literalLastFirstSeedAbsorb A b
  have edit : B = A-Matrix.vecMulVec u r := rfl
  have tail : ∀ j : Fin (s+1), τ<j → b j=0 := by
    intro j h
    exact False.elim (not_lt_of_ge (Fin.le_last j) h)
  have tap : (A.transpose *ᵥ b) τ=0 := transpose_tail_zero strict tail le_rfl
  have yy : reflectedClock A τ=0 := by
    change 1-nodes A (Fin.last s)=0
    rw [unit,sub_self]
  have r0 : r τ=0 := by
    simp only [r,first_seed_pointwise,Pi.sub_apply,tap,diag_apply,yy,zero_mul,sub_zero]
  have strictB : ∀ i j, i≤j → B i j=0 := by
    intro i j ij
    rw [edit,show (A-Matrix.vecMulVec u r) i j = A i j-u i*r j from rfl,strict i j ij]
    by_cases endi : i=τ
    · have endj : j=τ := le_antisymm (Fin.le_last j) (endi ▸ ij)
      rw [endj,r0,mul_zero,sub_zero]
    · have ui : u i=0 := by simp [u,coordinate,endi]
      rw [ui,zero_mul,sub_zero]
  have paid : r ∈ annih (treeSpace A (p-2)) :=
    reflectedStageRow_annih ho (p-2) 0 (by omega)
  have same (t : FiniteRootedTree) (ht : (t.order : ℕ)≤p) : Φ t B=Φ t A := by
    rw [edit]
    exact finite_rank_one_edit_next_profiles u r paid t (by omega)
  have clock : nodes B=nodes A := by
    have q : (1 : Fin (s+1) → K)∈treeSpace A (p-2) := by
      change Φ FiniteRootedTree.leaf A∈_
      exact Φ_mem_treeSpace _ _ (by change 1 ≤ p-2+1; omega)
    have rv : r ⬝ᵥ (1 : Fin (s+1) → K)=0 := mem_annih.mp paid _ q
    change B *ᵥ (1 : Fin (s+1) → K)=A *ᵥ (1 : Fin (s+1) → K)
    rw [edit,Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,rv]
    simp
  have paired : u ⬝ᵥ b = 1 := by
    rw [dotProduct_comm,←row_apply]
    change row b ((b τ)⁻¹ • coordinate τ)=1
    rw [map_smul,row_coordinate,smul_eq_mul,inv_mul_cancel₀ live]
  have transpose : B.transpose *ᵥ b = A.transpose *ᵥ b-r := by
    rw [edit,Matrix.transpose_sub,Matrix.transpose_vecMulVec,Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec,paired]
    simp
  have yEq : reflectedClock B=reflectedClock A := by
    simp only [reflectedClock,clock]
  have aligned : firstSeed B b=0 := by
    rw [first_seed_pointwise,transpose,yEq]
    change A.transpose *ᵥ b-(firstSeed A b)-diag (reflectedClock A) b=0
    rw [first_seed_pointwise,sub_sub_cancel,sub_self]
  have orderB : HasOrder p B b := by
    rw [edit]
    exact finite_rank_one_edit_order ho atLeast u r paid
  exact ⟨strictB,clock,same,orderB,aligned⟩

#print axioms strict_literal_last_seed_absorption

end
end RKResearch.Certified.Graded.Reverse
