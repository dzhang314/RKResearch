module

public import Endpoint

@[expose] public section
namespace ERKEndpoint
open Lean.Grind
universe u v

namespace Tree
private theorem decomp {α : Type u} {x : α} {cs : List α} (h : x∈cs) :
    ∃ a b, cs=a++x::b := by
  induction cs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e|h
    · subst y;exact ⟨[],ys,rfl⟩
    · obtain ⟨a,b,e⟩:=ih h;exact ⟨y::a,b,by simp [e]⟩

/-- Genuine physical cut below the first double-leakage order: every nonempty
nonunary reduces by one root leaf on all active stages. Child primitives may have
arbitrary unrelated errors at and above k. -/
theorem cut_even {I : Type u} {K : Type v} [CommRing K]
    (P : I→Tree→K) (c : I→K) (k : Nat) (hk : 2≤k)
    (small : ∀ t, t.order<k → ∀ i,P i t=(c i)^t.order)
    (t : Tree) (ht : t.order≤2*k) :
    t=.leaf ∨ (∃ s,t=.graft .leaf s) ∨
      ∃ s,s.order+1=t.order ∧ (fun i => profile (P i) t) =
        (fun i => c i*profile (P i) s) := by
  let cs:=t.kids
  have et : node cs=t := node_kids t
  have hmass : 1+mass cs=t.order := by rw [←et,order_node]
  have pLeaf (i : I) : P i .leaf=c i := by
    have h:=small .leaf (by simp only [order];omega) i
    simp only [order] at h;grind
  by_cases q : ∃ s∈cs,s.order<k
  · obtain ⟨s,hs,small_s⟩:=q
    obtain ⟨a,z,hcs⟩:=decomp hs
    let prev:=node (List.replicate (s.order-1) .leaf++a++z)
    have sn:=order_pos s
    refine Or.inr (Or.inr ⟨prev,?_,?_⟩)
    · rw [←et,hcs];simp only [prev,order_node,mass_append,mass_replicate,mass];omega
    · funext i;rw [←et,hcs]
      simp only [prev,profile_node,forest_append,forest_leaves,forest,small s small_s i,pLeaf]
      have ns:s.order=s.order-1+1 := by omega
      rw [ns] at *;grind
  · cases m : cs with
    | nil => exact Or.inl (by rw [←et,m];rfl)
    | cons a as' =>
      cases as' with
      | nil => exact Or.inr (Or.inl ⟨a,by rw [←et,m];rfl⟩)
      | cons b bs =>
        have ha : k≤a.order := by
          by_cases e:a.order<k
          · exact False.elim (q ⟨a,by simp [m],e⟩)
          · omega
        have hb : k≤b.order := by
          by_cases e:b.order<k
          · exact False.elim (q ⟨b,by simp [m],e⟩)
          · omega
        rw [m] at hmass;simp only [mass] at hmass;omega
end Tree

def Pays {I : Type u} {K : Type v} [CommRing K] (P : I→Tree→K)
    (q : (I→K)→K) (m : Nat→K) (n : Nat) :=
  ∀ t, t.order≤n → q (fun i => Tree.profile (P i) t)=m t.order

/-- A genuine one-grade advance. Both rows already pay size n; the unary rule
can be obtained directly by a physical adjoint, and the consecutive leaf identity
may contain a null row. No individual nonunary conditions at grade n+1 are assumed. -/
theorem extend_even {I : Type u} {K : Type v} [CommRing K]
    (P : I→Tree→K) (c : I→K) (k n : Nat) (hk : 2≤k) (hn : 0<n) (top : n+1≤2*k)
    (small : ∀ t,t.order<k → ∀ i,P i t=(c i)^t.order)
    (q p theta : (I→K)→K) (mu nu : Nat→K) (a g : K)
    (paid : Pays P q mu n) (next : Pays P p nu n)
    (null : Pays P theta (fun _ => 0) n)
    (adj : ∀ t,t.order≤n → q (fun i => P i t)=mu (1+t.order))
    (leaf : ∀ f,q (fun i => c i*f i)=q f-a*p f-g*theta f)
    (mom : ∀ j,0<j → j≤n → mu j-a*nu j=mu (j+1)) : Pays P q mu (n+1) := by
  intro t ht
  rcases Tree.cut_even P c k hk small t (by omega) with h|⟨t',h⟩|⟨s,sz,er⟩
  · subst t;exact paid _ (by simp [Tree.order];omega)
  · subst t
    have v : (fun i => Tree.profile (P i) (.graft .leaf t'))=(fun i => P i t') :=
      funext (fun i => by simp [Tree.profile];grind)
    rw [v];apply adj;simp only [Tree.order] at ht;omega
  · rw [er,leaf,paid s (by omega),next s (by omega),null s (by omega)]
    have hh:=mom s.order (Tree.order_pos s) (by omega)
    rw [←sz,←hh];grind

/-- A clone/null correction that is orthogonal on unaries and whose multiplication
by clock routes back to itself plus an old lower-grade null kills every root through p.
This is the nonunary part of both new scalar-clock insertions. -/
theorem grow_null_even {I : Type u} {K : Type v} [CommRing K]
    (P : I→Tree→K) (c : I→K) (k p : Nat) (hk : 2≤k) (top : p≤2*k)
    (small : ∀ t,t.order<k→∀ i,P i t=(c i)^t.order)
    (d theta : (I→K)→K) (a g : K)
    (base : d (fun _=>1)=0)
    (adj : ∀ t,t.order<p → d (fun i=>P i t)=0)
    (null : ∀ t,t.order<p → theta (fun i=>Tree.profile (P i) t)=0)
    (link : ∀ f,d (fun i=>c i*f i)=a*d f+g*theta f) :
    Pays P d (fun _=>0) p := by
  have all : ∀ n t, t.order=n → n≤p → d (fun i=>Tree.profile (P i) t)=0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t ho hn
      rcases Tree.cut_even P c k hk small t (by omega) with h|⟨s,h⟩|⟨s,sz,er⟩
      · subst t;exact base
      · subst t
        have vr : (fun i=>Tree.profile (P i) (.graft .leaf s))=(fun i=>P i s) :=
          funext (fun i=>by simp [Tree.profile];grind)
        rw [vr];apply adj;simp only [Tree.order] at ho;omega
      · rw [er,link,ih s.order (by omega) s rfl (by omega),null s (by omega)];grind
  exact fun t ht=>all t.order t rfl ht

#print axioms Tree.cut_even
#print axioms extend_even
#print axioms grow_null_even
end ERKEndpoint
