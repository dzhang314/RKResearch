module

public import ERKFiniteRowEditNext

@[expose] public section

/-! # A late paid receiver repairs a homogeneous unary-only order error -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}
variable {A : Matrix (Fin n) (Fin n) K} {b η : Fin n → K} {κ : K}

/-- At a unary root this is the residual functional of its child.
Other tree shapes have no proposed error. -/
def unaryDefectRead (A : Matrix (Fin n) (Fin n) K) (η : Fin n → K) :
    FiniteRootedTree → K
  | .butcherProduct .leaf t => row η (Φ t A)
  | _ => 0

/-- Only the exact order-p rooted identities are asserted, with their
factorials intact. The error is zero at every nonunary root. -/
def HasOnlyUnaryDefect (p : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (b η : Fin n → K) (κ : K) : Prop :=
  ∀ t : FiniteRootedTree, (t.order : ℕ)=p →
    (t.factorial : K)*(row b (Φ t A)+κ*unaryDefectRead A η t)=1

/-- A genuine strict incoming-row adjustment repairs a one-grade unary
defect when the stage is already paid and lies strictly after all possible
nonzero defect coordinates. All previous numerical profiles survive. -/
theorem strict_late_row_repairs_unary_defect
    (strict : ∀ i j, i ≤ j → A i j = 0) (enough : 3≤p)
    (previous : HasOrder (p-1) A b) (gap : HasOnlyUnaryDefect p A b η κ)
    (j : Fin n) (live : b j≠0)
    (early : ∀ i : Fin n, j ≤ i → η i = 0) (pay : η∈annih (treeSpace A (p-3))) :
    ∃ U : Matrix (Fin n) (Fin n) K, (∀ i k, i ≤ k → U i k = 0) ∧ HasOrder p U b ∧
      ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p-1 → Φ t U=Φ t A := by
  let u : Fin n → K := (-(κ/b j)) • coordinate j
  let U := A-Matrix.vecMulVec u η
  have strictU : ∀ i k, i ≤ k → U i k = 0 := by
    intro i k ik
    change A i k - u i*η k=0
    rw [strict i k ik]
    by_cases eq : i=j
    · subst i
      rw [early k ik,mul_zero,sub_zero]
    · classical
      have h : u i=0 := by simp [u,coordinate,eq]
      rw [h,zero_mul,sub_zero]
  have same (t : FiniteRootedTree) (ht : (t.order : ℕ)≤p-1) : Φ t U=Φ t A :=
    finite_rank_one_edit_next_profiles u η pay t (by omega)
  have weight : b ⬝ᵥ u=-κ := by
    change row b ((-(κ/b j)) • coordinate j)=-κ
    rw [map_smul,row_coordinate,smul_eq_mul,neg_mul,div_mul_cancel₀ _ live]
  have step (t : FiniteRootedTree) : U*ᵥΦ t A =
      A*ᵥΦ t A - (row η (Φ t A)) • u := by
    change (A-Matrix.vecMulVec u η)*ᵥΦ t A=_
    rw [Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,row_apply]
  have editRead (t : FiniteRootedTree) (ht : (t.order : ℕ)≤p-1) :
      row b (Φ (.leaf ◂ t) U) =
        row b (Φ (.leaf ◂ t) A)+κ*row η (Φ t A) := by
    simp only [Φ,one_mul,same t ht,step]
    rw [map_sub,map_smul,smul_eq_mul,row_apply b u,weight]
    ring
  refine ⟨U,strictU,?_,same⟩
  intro t ht
  by_cases lt : (t.order : ℕ)≤p-1
  · change (t.factorial : K)*(b ⬝ᵥ Φ t U)=1
    rw [same t lt]
    exact previous t lt
  have top : (t.order : ℕ)=p := by omega
  have H := gap t top
  change (t.factorial : K)*row b (Φ t U)=1
  cases t with
  | leaf => simp only [FiniteRootedTree.order,PNat.one_coe] at top; omega
  | butcherProduct left right =>
    have budget : (left.order : ℕ)+(right.order : ℕ)=p := by
      simpa only [FiniteRootedTree.order,PNat.add_coe] using top
    have lp := left.order.pos
    have rp := right.order.pos
    cases left with
    | leaf =>
      rw [editRead right (by omega)]
      exact H
    | butcherProduct a d =>
      have m : (a.order : ℕ)+(d.order : ℕ)+(right.order : ℕ)=p := by
        simpa only [FiniteRootedTree.order,PNat.add_coe] using budget
      have ap := a.order.pos
      have dp := d.order.pos
      have cut : row η (Φ right A)=0 :=
        mem_annih.mp pay _ (Φ_mem_treeSpace A _ (by omega))
      have er : U*ᵥΦ right A=A*ᵥΦ right A := by
        rw [step,cut,zero_smul,sub_zero]
      have al : ((FiniteRootedTree.butcherProduct a d).order : ℕ) ≤ p-1 := by
        simpa only [FiniteRootedTree.order,PNat.add_coe] using (show
          (a.order : ℕ)+(d.order : ℕ)≤p-1 by omega)
      have sameTree : Φ ((a ◂ d) ◂ right) U=Φ ((a ◂ d) ◂ right) A := by
        change Φ (a ◂ d) U * (U*ᵥΦ right U) = Φ (a ◂ d) A * (A*ᵥΦ right A)
        rw [same (a ◂ d) al,same right (by omega),er]
      rw [sameTree]
      simpa only [unaryDefectRead,mul_zero,add_zero] using H

#print axioms strict_late_row_repairs_unary_defect

end
end RKResearch.Certified.Graded.Reverse
