module
public import RKCert.NearOrder.ExactSpineConstantWindow

@[expose] public section
namespace RKCert.NearOrder
open RKCert.Paired Module
open scoped BigOperators Matrix

/-- Thirteen fixed rooted-tree conditions, with the three repeated
chain readings represented only once. -/
def thirteenSpineTrees (p : ℕ) : List Tree :=
  [Tree.chain (p-4), Tree.chain (p-3), Tree.chain (p-2), Tree.chain (p-1),
   spineTree (p-5) 1 1, spineTree (p-5) 2 1, spineTree (p-5) 3 1,
   spineTree (p-5) 1 2, spineTree (p-5) 2 2,
   spineTree (p-4) 1 1, spineTree (p-4) 2 1, spineTree (p-4) 1 2,
   spineTree (p-3) 1 1]

theorem thirteenSpineTrees_length (p : ℕ) : (thirteenSpineTrees p).length=13 := rfl

theorem extendSpine_chain (r k : ℕ) :
    extendSpine r (Tree.chain k)=Tree.chain (k+r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [extendSpine,ih]; rfl

theorem spineTree_zero_leaves (r k : ℕ) :
    spineTree r 0 k=Tree.chain (k+r) := by
  simpa only [spineTree,Tree.addLeaves] using extendSpine_chain r k

/-- The sixteen indexed readings reduce to this fixed list. -/
theorem thirteenSpineTrees_mem (p m j k q : ℕ) (hp : 5≤p)
    (h3 : 3≤m) (h5 : m≤5)
    (hk : k=1 ∨ k=2 ∨ (m=4 ∧ k=3))
    (hj : j≤3) (hq : q≤3) (hg : k+j+1+q=m) :
    spineTree (p-m) j k ∈ thirteenSpineTrees p := by
  by_cases hj0 : j=0
  · subst j
    rw [spineTree_zero_leaves]
    have hidx : k+(p-m)=p-4 ∨ k+(p-m)=p-3 ∨
        k+(p-m)=p-2 ∨ k+(p-m)=p-1 := by omega
    rcases hidx with h|h|h|h <;> rw [h] <;> simp [thirteenSpineTrees]
  · have hm : m=3 ∨ m=4 ∨ m=5 := by omega
    rcases hm with rfl|rfl|rfl
    · have hh : j=1 ∧ k=1 := by omega
      obtain ⟨rfl,rfl⟩:=hh
      simp [thirteenSpineTrees]
    · have hh : (j=1 ∧ k=1) ∨ (j=2 ∧ k=1) ∨ (j=1 ∧ k=2) := by omega
      rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [thirteenSpineTrees]
    · have hh : (j=1 ∧ k=1) ∨ (j=2 ∧ k=1) ∨ (j=3 ∧ k=1) ∨
          (j=1 ∧ k=2) ∨ (j=2 ∧ k=2) := by omega
      rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [thirteenSpineTrees]

theorem thirteenSpineTrees_order {p : ℕ} (hp : 5≤p)
    {t : Tree} (ht : t∈thirteenSpineTrees p) : t.order≤p := by
  simp only [thirteenSpineTrees,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Tree.order_chain,order_spineTree] <;> omega

variable {R : Type*} [CommRing R] {s p : ℕ}

/-- The literal denominator-cleared order conditions on the list,
not a predicate involving a weighted or reversed tableau. -/
def HasThirteenSpineOrder (A : Fin s→Fin s→R) (b : Vec R s) (p : ℕ) : Prop :=
  ∀ t ∈ thirteenSpineTrees p, (t.density:R)*weight A b t=1

theorem thirteenSpine_of_treeOrder {A : Fin s→Fin s→R} {b : Vec R s}
    (h : HasTreeOrderAtLeast A b p) (hp : 5≤p) : HasThirteenSpineOrder A b p := by
  intro t ht
  exact h t (thirteenSpineTrees_order hp ht)

theorem thirteenSpine_sparseFiveWindow {A : Fin p→Fin p→R} {b : Vec R p}
    (h : HasThirteenSpineOrder A b p) (hp : 5≤p) : HasSparseFiveWindowOrder A b := by
  intro m j k q h3 h5 hm hk hj hq hg
  rw [←show spineMoment A b p (p-m) j k =
      row (tallRow A b p m) (diag (fun i=>nodes A i^j)
        (((mat A : Module.End R (Vec R p))^k) 1)) by
    simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply,Nat.add_zero] using
      (tallRow_spine A b p m 0 j k).symm]
  exact spineMoment_targetDeficit_of_condition (p-m) j k q (by omega)
    (h _ (thirteenSpineTrees_mem p m j k q hp h3 h5 hk hj hq hg))

/-- Constant thirteen-condition lower bound for every positive
coefficient domain admitting the conditions. -/
theorem explicit_thirteenSpine_stage_bound [Nontrivial R]
    {A : Fin s→Fin s→R} {b : Vec R s} (ha : StrictLower A)
    (h : HasThirteenSpineOrder A b p) (hp : 5≤p) : p+1≤s := by
  have hchain := h (Tree.chain (p-1)) (by simp [thirteenSpineTrees])
  have hc : (p.factorial:R)*row b (((mat A : Module.End R (Vec R s))^(p-1)) 1)=1 := by
    rw [Tree.density_chain,Nat.sub_add_cancel (by omega : 1≤p)] at hchain
    simpa only [weight,stageWeight_chain_lin,row_apply] using hchain
  have hps : p≤s := by
    by_contra hsmall
    have hz : (((mat A : Module.End R (Vec R s))^(p-1)) 1)=0 := by
      have hfrom := mat_pow_from (v:=(1:Vec R s)) (k:=0) ha
        (by intro i hi; omega) (p-1)
      ext i
      exact hfrom i (by have := i.isLt; omega)
    rw [hz,map_zero,mul_zero] at hc
    exact zero_ne_one hc
  by_contra hstage
  have hs : s=p := by omega
  subst s
  exact sparseFiveWindow_impossible ha (thirteenSpine_sparseFiveWindow h hp) hp

end RKCert.NearOrder
