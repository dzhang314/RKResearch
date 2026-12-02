module

public import ERKAffineTailProduct
public import ERKLinearTailAdvancePointwise
public import ERKNativePhysicalZeroColumnCut

@[expose] public section

/-! # Exact unused physical columns and crops in affine tail calculations -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}

private theorem coordinate_other {i j : Fin n} (h : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,h]

/-- A raw paid coordinate outside the two affine anchors, with a zero
column in the retained strict matrix, is an entirely unused original
physical stage. The original terminal read may copy this coordinate:
its original column is zero by strictness, so it creates no tap. -/
theorem affine_paid_off_anchor_dead_column
    {A : Matrix (Fin (n+2)) (Fin (n+2)) K}
    (strict : ∀ i j, i≤j → A i j=0)
    {a d i : Fin n} (ia : i≠a) (id : i≠d) (θ : K) (choice : Fin n⊕K)
    (retained : ∀ j : Fin n, prefixMatrix A (pairPrefixBound n) j i=0)
    (advance : let P := affineReadbackRow a d θ
       let T := affineTailTerminalReadback a d choice
       mat A (linearTailCopy P T (coordinate i))=
         linearTailCopy P T (mat (prefixMatrix A (pairPrefixBound n)) (coordinate i))) :
    ∀ j : Fin (n+2), A j (pairIn i)=0 := by
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let B := prefixMatrix A (pairPrefixBound n)
  have eq : mat B (coordinate (K:=K) i)=0 := by
    funext j
    change row (B j) (coordinate i)=0
    rw [row_coordinate]
    exact retained j
  have sz : S (0 : Fin n→K)=0 := by
    funext j
    refine Fin.lastCases ?_ (fun j=>?_ ) j
    · change linearTailCopy P T 0 (pairLast n)=0
      rw [linearTailCopy_last,map_zero]
    · refine Fin.lastCases ?_ (fun k=>?_) j
      · change linearTailCopy P T 0 (pairPenult n)=0
        rw [linearTailCopy_penult,map_zero]
      · change linearTailCopy P T 0 (pairIn k)=0
        exact linearTailCopy_left P T 0 k
  have ph : P i=0 := by
    change (((1-θ) • coordinate (K:=K) a+θ • coordinate (K:=K) d) : Fin n→K) i=0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coordinate_other ia,coordinate_other id,mul_zero,add_zero]
  have av : mat A (S (coordinate i))=0 := by
    change mat A (S (coordinate i))=S (mat B (coordinate i)) at advance
    rw [advance,eq,sz]
  intro j
  have e := congrFun av j
  change row (A j) (S (coordinate i))=0 at e
  rw [←linearTailFold_read P T,row_coordinate] at e
  have jt : A j (pairLast n)=0 := strict j _ (Fin.le_last j)
  simpa only [linearTailFold,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ph,jt,mul_zero,zero_mul,
    add_zero,prefixRestrict_apply] using e

/-- Two original dead columns with opposite weights and exact equal
paid profiles can both be cropped at the paid order. This is direct
original-stage deletion, not a continuation of a folded higher order. -/
theorem strict_crop_two_unused_equal_profile_weights
    {A : Matrix (Fin (n+2)) (Fin (n+2)) K} {b : Fin (n+2)→K}
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder p A b)
    {i j : Fin (n+2)} (ij : i≠j) (deadI : ∀ x,A x i=0) (deadJ : ∀ x,A x j=0)
    (weights : b i+b j=0)
    (echo : ∀ t : FiniteRootedTree, (t.order : ℕ)≤p → Φ t A i=Φ t A j) :
    ∃ (B : Matrix (Fin n) (Fin n) K) (w : Fin n→K),
      (∀ i j,i≤j → B i j=0) ∧ HasOrder p B w := by
  classical
  let S := ((Finset.univ : Finset (Fin (n+2))).erase i).erase j
  let w : Fin (n+2)→K := fun k=>if k=i ∨ k=j then 0 else b k
  have out (x : Fin (n+2)) (hx : x∉S) : x=i ∨ x=j := by
    by_contra! h
    exact hx (by simp [S,h.1,h.2])
  have jIn : j∈(Finset.univ : Finset (Fin (n+2))).erase i := by simp [ij.symm]
  have cnt : S.card=n := by
    change ((Finset.univ.erase i).erase j).card=n
    rw [Finset.card_erase_of_mem jIn,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have clear : PhysicalCropNoInput S A := by
    intro x _ y hy
    rcases out y hy with rfl|rfl
    · exact deadI _
    · exact deadJ _
  have wClear (x : Fin (n+2)) (hx : x∉S) : w x=0 := by simp [w,out x hx]
  have split : b=w+b i • coordinate i+b j • coordinate j := by
    funext x
    by_cases hi : x=i
    · subst x
      simp [w,coordinate,ij]
    · by_cases hj : x=j
      · subst x
        simp [w,coordinate,ij.symm]
      · simp [w,coordinate,hi,hj]
  have ord : HasOrder p A w := by
    intro t ht
    let v := Φ t A
    have paid : row b v=row w v := by
      have e : row v b=row v (w+b i • coordinate i+b j • coordinate j) := congrArg (row v) split
      rw [map_add,map_add,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul] at e
      have equal : v i=v j := echo t ht
      rw [equal,add_assoc,←add_mul,weights,zero_mul,add_zero] at e
      simpa only [row_apply,dotProduct_comm] using e
    change (t.factorial : K)*row w v=1
    rw [←paid]
    exact ho t ht
  exact ⟨physicalCropMatrix S cnt A,physicalCropColumn S cnt w,
    physical_crop_strict S cnt strict,physical_crop_ordinary_order S cnt clear wClear ord⟩

#print axioms affine_paid_off_anchor_dead_column
#print axioms strict_crop_two_unused_equal_profile_weights

end
end RKResearch.Certified.Graded.Reverse
