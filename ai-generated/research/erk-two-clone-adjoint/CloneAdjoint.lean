module

public import Init

@[expose] public section
namespace ERKCloneAdjoint
open Lean.Grind
universe u v

def childrenSize {I : Type u} (s : I → Nat) : List I → Nat
  | [] => 0
  | x :: xs => s x + childrenSize s xs

def stageProduct {I : Type u} {K : Type v} [CommRing K] (f : I → K) : List I → K
  | [] => 1
  | x :: xs => f x * stageProduct f xs

private theorem lengthBound {I : Type u} (s : I → Nat) (pos : ∀ i, 0 < s i) (xs : List I) :
    xs.length ≤ childrenSize s xs := by
  induction xs with
  | nil => simp [childrenSize]
  | cons x xs ih =>
    have hh := pos x
    simp only [List.length_cons, childrenSize]
    omega

private theorem memberBound {I : Type u} (s : I → Nat) (pos : ∀ i, 0 < s i)
    {i : I} {xs : List I} (h : i ∈ xs) :
    s i + xs.length ≤ childrenSize s xs + 1 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with hx | ht
    · subst i
      have hl := lengthBound s pos xs
      simp only [List.length_cons, childrenSize]
      omega
    · have hi := ih ht
      have hp := pos x
      simp only [List.length_cons, childrenSize]
      omega

private theorem congrProduct {I : Type u} {K : Type v} [CommRing K]
    (f g : I → K) (xs : List I) (h : ∀ i ∈ xs, f i = g i) :
    stageProduct f xs = stageProduct g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [stageProduct, he, hr]

/-- Two stage primitives agreeing on all child derivatives of size below p give
the same root product on every tree through p and every nonunary through p+1.
The children can be listed in any order; no tree enumeration is assumed. -/
theorem cloneRange {I : Type u} {K : Type v} [CommRing K]
    (s : I → Nat) (pos : ∀ i, 0 < s i) (p : Nat) (f g : I → K)
    (agree : ∀ i, s i < p → f i = g i) (cs : List I)
    (covered : childrenSize s cs + 1 ≤ p ∨
      (childrenSize s cs + 1 ≤ p + 1 ∧ 2 ≤ cs.length)) :
    stageProduct f cs = stageProduct g cs := by
  apply congrProduct f g cs
  intro i hi
  apply agree
  have hm := memberBound s pos hi
  have hn : 0 < cs.length := by
    cases cs with
    | nil => simp at hi
    | cons => simp
  rcases covered with h | ⟨h, hn'⟩ <;> omega

/-- The one-clone unary correction exactly cancels the original adjoint defect. -/
theorem oneUnary {K : Type u} [CommRing K] (d α θ target old fresh prior : K)
    (hold : old = target - d*α*θ) (hnew : fresh-prior = d*θ) :
    old+α*(fresh-prior)=target := by grind

/-- Evaluate on an arbitrary test column. If the first clone adds θ to its
donor, and the second adds θ+δ·dv, these output masses route the next adjoint. -/
theorem twoCloneAdjoint {K : Type u} [CommRing K] (old target α b γ θ δ dv : K)
    (hold : old=target-α*θ) (hmod : b*δ=γ) :
    old+(α-b)*θ+b*(θ+δ*dv)=target+γ*dv := by grind

/-- The only remaining mixed-size leaf correction in the concrete 16-stage
staircase has this coefficient. Both assumptions are visible scalar identities. -/
theorem twoClockLeaf {K : Type u} [CommRing K] (v u α b γ : K)
    (hjet : (1-v)*α=3*γ) (hroute : (u-v)*b=γ) :
    (α-b)*v+b*u=α-2*γ := by grind

#print axioms cloneRange
#print axioms oneUnary
#print axioms twoCloneAdjoint
#print axioms twoClockLeaf
end ERKCloneAdjoint
