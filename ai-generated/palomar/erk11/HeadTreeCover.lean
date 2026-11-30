module

public import Endpoint

@[expose] public section

namespace ERKEndpoint
namespace Tree

/-- Finite coverage of all ordered binary graft expressions, with no
isomorphism, child permutation or representative assumption. -/
def through : Nat→List Tree
  | 0 => []
  | n+1 => .leaf :: (through n).flatMap (fun a =>
      ((through n).filter (fun b=>decide ((.graft a b : Tree).order≤n+1))).map (.graft a))

theorem mem_through (t : Tree) (n : Nat) (h:t.order≤n) : t∈through n := by
  induction n generalizing t with
  | zero =>
    have pos := t.order_pos
    omega
  | succ n ih =>
    cases t with
    | leaf => exact List.mem_cons_self ..
    | graft a b =>
      have ha := a.order_pos
      have hb := b.order_pos
      have g : a.order+b.order≤n+1 := h
      have a_old : a∈through n := ih a (by omega)
      have b_old : b∈through n := ih b (by omega)
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a,a_old,?_⟩
      apply List.mem_map_of_mem
      exact List.mem_filter.mpr ⟨b_old,decide_eq_true h⟩

theorem checked_through_count :
    [1,2,3,4,5,6].map (fun n=>(through n).length)=[1,2,4,9,23,65] :=
  by decide +kernel

theorem allUpToFive (P : Tree→Prop) (h: ∀ t∈through 5,P t) :
    ∀ t,t.order≤5→P t :=
  fun t ht=>h t (mem_through t 5 ht)

theorem allUpToSix (P : Tree→Prop) (h: ∀ t∈through 6,P t) :
    ∀ t,t.order≤6→P t :=
  fun t ht=>h t (mem_through t 6 ht)

#print axioms mem_through
#print axioms checked_through_count
end Tree
end ERKEndpoint
