module
public import RKCert.ReviewedNative.FiniteFieldPrefixCodes

@[expose] public section
namespace RKResearch.Certified.TreeSignatureStability
open RKResearch FiniteRootedTree FiniteSeries FiniteFieldPrefixCodes NilpotentFeedback
open scoped Classical FiniteRootedTree
noncomputable section

theorem branch_height_lt {t u : FiniteRootedTree} (hu : u ∈ branches t) :
    treeHeight u < treeHeight t := by
  induction t with
  | leaf => simp [branches] at hu
  | butcherProduct t v ht hv =>
    simp only [branches,List.mem_cons] at hu
    change treeHeight u < max (treeHeight t) (treeHeight v+1)
    rcases hu with rfl|hu
    · omega
    · have hh := ht hu
      omega

theorem treeHeight_lt_order (t : FiniteRootedTree) : treeHeight t < t.order.val := by
  induction t with
  | leaf => decide
  | butcherProduct t u ht hu =>
    simp only [treeHeight,order,PNat.add_coe]
    omega

/-- Extend a multiplicity vector by zero outside an embedding of its
coordinate index. -/
def extendVector {α β : Type*} {q : ℕ} (e : α ↪ β) (hq : 0 < q)
    (a : α → Fin q) (k : β) : Fin q :=
  if h : k ∈ Set.range e then a (Classical.choose h) else ⟨0,hq⟩

theorem extendVector_at {α β : Type*} {q : ℕ} (e : α ↪ β) (hq : 0 < q)
    (a : α → Fin q) (j : α) : extendVector e hq a (e j) = a j := by
  let h : e j ∈ Set.range e := ⟨j,rfl⟩
  have he : Classical.choose h = j := e.injective (Classical.choose_spec h)
  simp [extendVector,h]

theorem extendVector_injective {α β : Type*} {q : ℕ} (e : α ↪ β) (hq : 0 < q) :
    Function.Injective (extendVector e hq) := by
  intro a b he
  funext j
  have hh := congrFun he (e j)
  simpa only [extendVector_at] using hh

/-- Stable extension of finite-depth signature codes. The singleton
depth-zero code is represented by the empty multiplicity profile. -/
def codeEmbed (q : ℕ) (hq : 0 < q) : (p : ℕ) → Code q p ↪ Code q (p+1)
  | 0 => ⟨fun _ _ => ⟨0,hq⟩,by intro a b h; exact Subsingleton.elim a b⟩
  | p+1 => ⟨extendVector (codeEmbed q hq p) hq,extendVector_injective (codeEmbed q hq p) hq⟩

theorem reducedExponent_zero (q : ℕ) (hq : 1 < q) :
    reducedExponent q hq 0 = ⟨0,by omega⟩ := by
  apply Fin.ext
  simp [reducedExponent]

theorem signature_stable_height (q : ℕ) (hq : 1 < q) (p : ℕ)
    (t : FiniteRootedTree) (ht : treeHeight t < p) :
    codeEmbed q (by omega) p (signature q hq p t) = signature q hq (p+1) t := by
  classical
  induction p generalizing t with
  | zero => omega
  | succ p ih =>
    letI : DecidableEq (Code q p) := Classical.decEq _
    letI : DecidableEq (Code q (p+1)) := Classical.decEq _
    funext k
    let e := codeEmbed q (by omega) p
    let l := (branches t).map (signature q hq p)
    have hmap : (branches t).map (signature q hq (p+1)) = l.map e := by
      rw [show l.map e = (branches t).map (e ∘ signature q hq p) by simp [l,List.map_map]]
      apply List.map_congr_left
      intro u hu
      exact (ih u (by have hb := branch_height_lt hu; omega)).symm
    simp only [codeEmbed,Function.Embedding.coeFn_mk,signature]
    change extendVector e (by omega) (signature q hq (p+1) t) k =
      reducedExponent q hq (((branches t).map (signature q hq (p+1))).count k)
    rw [hmap]
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hk
      rw [extendVector_at,List.count_map_of_injective l e e.injective j]
      rfl
    · have hz : (l.map e).count k = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro hm
        obtain ⟨j,_,hj⟩ := List.mem_map.mp hm
        exact hk ⟨j,hj⟩
      simp [extendVector,hk,hz,reducedExponent]

theorem reducedExponent_eq_zero_iff (q : ℕ) (hq : 1 < q) (m : ℕ) :
    (reducedExponent q hq m).val = 0 ↔ m = 0 := by
  by_cases hm : m = 0 <;> simp [reducedExponent,hm]

theorem child_code_exists (q : ℕ) (hq : 1 < q) (p : ℕ)
    (t u : FiniteRootedTree)
    (he : signature q hq (p+1) t = signature q hq (p+1) u)
    {v : FiniteRootedTree} (hv : v ∈ branches t) :
    ∃ w ∈ branches u, signature q hq p v = signature q hq p w := by
  classical
  letI : DecidableEq (Code q p) := Classical.decEq _
  let k := signature q hq p v
  have ht : k ∈ (branches t).map (signature q hq p) :=
    List.mem_map.mpr ⟨v,hv,rfl⟩
  have hcount : 0 < ((branches t).map (signature q hq p)).count k :=
    List.count_pos_iff.mpr ht
  have he' := congrArg Fin.val (congrFun he k)
  change (reducedExponent q hq (((branches t).map (signature q hq p)).count k)).val =
    (reducedExponent q hq (((branches u).map (signature q hq p)).count k)).val at he'
  have hother : 0 < ((branches u).map (signature q hq p)).count k := by
    by_contra! h
    have hz : ((branches u).map (signature q hq p)).count k = 0 := by omega
    rw [hz,reducedExponent_zero] at he'
    exact (Nat.ne_of_gt hcount) ((reducedExponent_eq_zero_iff q hq _).mp he')
  obtain ⟨w,hw,heq⟩ := List.mem_map.mp (List.count_pos_iff.mp hother)
  exact ⟨w,hw,heq.symm⟩

theorem treeHeight_le_iff_branches (t : FiniteRootedTree) (h : ℕ) :
    treeHeight t ≤ h ↔ ∀ u ∈ branches t, treeHeight u+1 ≤ h := by
  induction t with
  | leaf => simp [branches]
  | butcherProduct t u ih _ =>
    simp only [treeHeight,max_le_iff,branches,List.mem_cons,ih]
    constructor
    · rintro ⟨h₁,h₂⟩ v (rfl|hv)
      · exact h₂
      · exact h₁ v hv
    · intro hv
      exact ⟨fun v hmem => hv v (Or.inr hmem),hv u (Or.inl rfl)⟩

/-- Equality of stable-depth signatures implies equality of actual tree
heights, including over a small finite field. -/
theorem treeHeight_eq_of_signature (q : ℕ) (hq : 1 < q) (p : ℕ)
    (t u : FiniteRootedTree) (ht : treeHeight t < p) (hu : treeHeight u < p)
    (he : signature q hq p t = signature q hq p u) :
    treeHeight t = treeHeight u := by
  induction p generalizing t u with
  | zero => omega
  | succ p ih =>
    have hle (a b : FiniteRootedTree) (ha : treeHeight a < p+1)
        (hb : treeHeight b < p+1)
        (hh : signature q hq (p+1) a = signature q hq (p+1) b) :
        treeHeight a ≤ treeHeight b := by
      rw [treeHeight_le_iff_branches]
      intro v hv
      obtain ⟨w,hw,heq⟩ := child_code_exists q hq p a b hh hv
      have hv0 := branch_height_lt hv
      have hw0 := branch_height_lt hw
      have hh' := ih v w (by omega) (by omega) heq
      omega
    exact le_antisymm (hle t u ht hu he) (hle u t hu ht he.symm)


/-- Select a sublist with any desired smaller count profile on labels,
without requiring the label map to be injective. -/
theorem exists_sublist_counts {α β : Type*} [DecidableEq β] (f : α → β)
    (l : List α) (m : β → ℕ) (hm : ∀ b,m b ≤ (l.map f).count b) :
    ∃ l' : List α,l'.Sublist l ∧ ∀ b,(l'.map f).count b = m b := by
  induction l generalizing m with
  | nil =>
    exact ⟨[],List.Sublist.refl _,fun b => by simpa using (Nat.eq_zero_of_le_zero (hm b)).symm⟩
  | cons a l ih =>
    by_cases hz : m (f a)=0
    · have hm' (b : β) : m b ≤ (l.map f).count b := by
        by_cases hb : b=f a
        · subst b; simp [hz]
        · have h := hm b
          simpa [List.count_cons,hb,Ne.symm hb] using h
      obtain ⟨l',hl,hl'⟩ := ih m hm'
      exact ⟨l',hl.cons a,hl'⟩
    · let m' (b : β) := if b=f a then m b-1 else m b
      have hm' (b : β) : m' b ≤ (l.map f).count b := by
        have h := hm b
        by_cases hb : b=f a
        · subst b
          simp [List.count_cons] at h
          simp only [m',if_pos rfl]
          omega
        · simpa [m',List.count_cons,hb,Ne.symm hb] using h
      obtain ⟨l',hl,hl'⟩ := ih m' hm'
      refine ⟨a::l',hl.cons_cons a,fun b => ?_⟩
      by_cases hb : b=f a
      · subst b
        simp [List.count_cons,hl',m',Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
      · simp [List.count_cons,hb,Ne.symm hb,hl',m']

def fromBranches : List FiniteRootedTree → FiniteRootedTree
  | [] => .leaf
  | u::l => fromBranches l ◂ u

@[simp] theorem branches_fromBranches (l : List FiniteRootedTree) :
    branches (fromBranches l) = l := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [fromBranches,branches,ih]

@[simp] theorem fromBranches_branches (t : FiniteRootedTree) :
    fromBranches (branches t) = t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu => simp [fromBranches,branches,ht]

theorem fromBranches_order (l : List FiniteRootedTree) :
    (fromBranches l).order.val = 1+(l.map fun t => t.order.val).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp [fromBranches,order,PNat.add_coe,ih]
    omega

theorem fromBranches_sublist_bounds {l l' : List FiniteRootedTree} (hl : l'.Sublist l) :
    (fromBranches l').order.val ≤ (fromBranches l).order.val ∧
      treeHeight (fromBranches l') ≤ treeHeight (fromBranches l) := by
  constructor
  · rw [fromBranches_order,fromBranches_order]
    exact Nat.add_le_add_left ((hl.map (fun t : FiniteRootedTree => t.order.val)).sum_le_sum (fun a _ => Nat.zero_le a)) _
  · rw [treeHeight_le_iff_branches,branches_fromBranches]
    intro u hu
    exact (treeHeight_le_iff_branches _ _).mp (le_rfl : treeHeight (fromBranches l) ≤ _)
      u (by simpa using hl.subset hu)

theorem reducedExponent_le (q : ℕ) (hq : 1 < q) (m : ℕ) :
    (reducedExponent q hq m).val ≤ m := by
  by_cases hm : m=0
  · simp [reducedExponent,hm]
  · have h := Nat.mod_le (m-1) (q-1)
    simp only [reducedExponent,if_neg hm]
    omega

/-- Every coordinatewise smaller root signature is attained by a
tree of no greater order or height, by deletion of selected branches. -/
theorem signature_lower_closed (q : ℕ) (hq : 1 < q) (p : ℕ) (t : FiniteRootedTree)
    (a : Code q (p+1)) (ha : ∀ k,a k ≤ signature q hq (p+1) t k) :
    ∃ u : FiniteRootedTree, signature q hq (p+1) u = a ∧
      u.order.val ≤ t.order.val ∧ treeHeight u ≤ treeHeight t := by
  classical
  letI : DecidableEq (Code q p) := Classical.decEq _
  let f := signature q hq p
  have hm (k : Code q p) : (a k).val ≤ ((branches t).map f).count k := by
    have hk : (a k).val ≤ (signature q hq (p+1) t k).val := ha k
    exact hk.trans (reducedExponent_le q hq _)
  obtain ⟨l,hl,hcount⟩ := exists_sublist_counts f (branches t) (fun k => (a k).val) hm
  refine ⟨fromBranches l,?_,?_⟩
  · funext k
    change reducedExponent q hq (((branches (fromBranches l)).map f).count k) = a k
    rw [branches_fromBranches,hcount]
    apply Fin.ext
    exact Ordinary.reducedExponent_eq_of_lt q hq _ (a k).isLt
  · simpa only [fromBranches_branches] using fromBranches_sublist_bounds hl


end
end RKResearch.Certified.TreeSignatureStability
