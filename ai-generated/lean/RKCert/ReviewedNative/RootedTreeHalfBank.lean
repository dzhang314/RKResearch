module

public import RKResearch.OrderConditions
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

/-! A meet-in-the-middle certificate for all reviewed tree expressions.
A subtree of order at most half the cutoff is carried by a forward span.
A larger subtree need only annihilate a small set of backward covectors.
Two large operands cannot occur in an in-range tree. -/
namespace RKResearch.Certified.RootedTreeHalfBank

open FiniteRootedTree

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

abbrev Row (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] := V →ₗ[R] R
abbrev Join (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] := V →ₗ[R] V →ₗ[R] V

theorem lift_span (f : V →ₗ[R] W) (S : Set V) (U : Submodule R W)
    (h : ∀ x∈S, f x∈U) {x} (hx : x∈Submodule.span R S) : f x∈U :=
  ((Submodule.span_le (p := U.comap f)).mpr (fun x hx => h x hx)) hx

theorem lift_bilinear (f : V →ₗ[R] V →ₗ[R] W) (S T : Set V) (U : Submodule R W)
    (h : ∀ x∈S, ∀ y∈T, f x y∈U) {x y}
    (hx : x∈Submodule.span R S) (hy : y∈Submodule.span R T) : f x y∈U := by
  apply lift_span (f x) T U _ hy
  intro b hb
  exact lift_span (f.flip b) S U (fun a ha => h a ha b hb) hx

def evaluateAt (v : V) : Row R V →ₗ[R] R where
  toFun l := l v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kill_span (S : Set (Row R V)) (v : V) (h : ∀ l∈S, l v=0)
    {l} (hl : l∈Submodule.span R S) : l v=0 :=
  ((Submodule.span_le (p := (evaluateAt v).ker)).mpr (fun l hl => h l hl)) hl

/-- The left argument is the varying feature. -/
def pullLeft (f : Join R V) (l : Row R V) : V →ₗ[R] Row R V where
  toFun y := l.comp (f.flip y)
  map_add' y z := by ext x; simp
  map_smul' s y := by ext x; simp

/-- The right argument is the varying feature. -/
def pullRight (f : Join R V) (l : Row R V) : V →ₗ[R] Row R V where
  toFun x := l.comp (f x)
  map_add' y z := by ext x; simp
  map_smul' s y := by ext x; simp

def feature (v0 : V) (f : Nat → Join R V) : FiniteRootedTree → V
  | .leaf => v0
  | .butcherProduct a c => f c.order (feature v0 f a) (feature v0 f c)

/-- All the algebraic premises below are imposed on the supplied generators,
not on arbitrary points of their spans, and do not require independence. -/
structure Bank (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (p cutoff : Nat) (v0 : V) (f : Nat → Join R V) where
  low : Nat → Set V
  high : Nat → Set (Row R V)
  cutoff_pos : 0<cutoff
  order_bound : p ≤ 2*cutoff+1
  leaf_low : v0∈Submodule.span R (low 1)
  low_join : ∀ i j, 0<i → 0<j → i+j≤p → i+j≤cutoff →
    ∀ x∈low i, ∀ y∈low j, f j x y∈Submodule.span R (low (i+j))
  boundary : ∀ i j, 0<i → 0<j → i+j≤p → cutoff<i+j → i≤cutoff → j≤cutoff →
    ∀ l∈high (i+j), ∀ x∈low i, ∀ y∈low j, l (f j x y)=0
  later_left : ∀ i j, 0<i → 0<j → i+j≤p → cutoff<i → j≤cutoff →
    ∀ l∈high (i+j), ∀ y∈low j, pullLeft (f j) l y∈Submodule.span R (high i)
  later_right : ∀ i j, 0<i → 0<j → i+j≤p → i≤cutoff → cutoff<j →
    ∀ l∈high (i+j), ∀ x∈low i, pullRight (f j) l x∈Submodule.span R (high j)

variable {p k : Nat} {v0 : V} {f : Nat → Join R V}

def Bank.Good (B : Bank R V p k v0 f) (n : Nat) (x : V) : Prop :=
  (n≤k → x∈Submodule.span R (B.low n)) ∧ (k<n → ∀ l∈B.high n, l x=0)

theorem Bank.join_good (B : Bank R V p k v0 f) {i j : Nat} {x y : V}
    (hi : 0<i) (hj : 0<j) (bound : i+j≤p) (hx : B.Good i x) (hy : B.Good j y) :
    B.Good (i+j) (f j x y) := by
  constructor
  · intro hn
    exact lift_bilinear (f j) _ _ _ (B.low_join i j hi hj bound hn)
      (hx.1 (by omega)) (hy.1 (by omega))
  · intro hn l hl
    by_cases hlx : i≤k
    · by_cases hly : j≤k
      · exact lift_bilinear (f j) _ _ l.ker (B.boundary i j hi hj bound hn hlx hly l hl)
          (hx.1 hlx) (hy.1 hly)
      · have tail : k<j := by omega
        have h := lift_span (pullRight (f j) l) _ _ (B.later_right i j hi hj bound hlx tail l hl) (hx.1 hlx)
        exact kill_span _ y (hy.2 tail) h
    · have tail : k<i := by omega
      have prior := B.order_bound
      have hly : j≤k := by omega
      have h := lift_span (pullLeft (f j) l) _ _ (B.later_left i j hi hj bound tail hly l hl) (hy.1 hly)
      exact kill_span _ x (hx.2 tail) h

/-- This covers every actual tree, regardless of multiplicity of alternative
presentation of a non-plane tree. -/
theorem Bank.cover (B : Bank R V p k v0 f) (t : FiniteRootedTree)
    (ht : (t.order:Nat)≤p) : B.Good t.order (feature v0 f t) := by
  induction t with
  | leaf =>
    refine ⟨fun _ => B.leaf_low,?_⟩
    intro h
    have hp := B.cutoff_pos
    change k<1 at h
    omega
  | butcherProduct a c ha hc =>
    have hsum : (a.order:Nat)+(c.order:Nat)≤p := by
      simpa only [order,PNat.add_coe] using ht
    exact B.join_good a.order.pos c.order.pos hsum (ha (by omega)) (hc (by omega))

/-- Low outputs are tested on low generators; a high output row merely
needs to belong to the span of the corresponding backward generators. -/
theorem Bank.output (B : Bank R V p k v0 f) (out : Nat → Row R V)
    (hlow : ∀ n, 0<n → n≤p → n≤k → ∀ x∈B.low n, out n x=0)
    (hhigh : ∀ n, k<n → n≤p → out n∈Submodule.span R (B.high n))
    (t : FiniteRootedTree) (ht : (t.order:Nat)≤p) : out t.order (feature v0 f t)=0 := by
  have h := B.cover t ht
  by_cases hh : (t.order:Nat)≤k
  · exact ((Submodule.span_le (p := (out t.order).ker)).mpr (fun x hx => hlow _ t.order.pos ht hh x hx)) (h.1 hh)
  · have lh : k<(t.order:Nat) := by omega
    exact kill_span _ _ (h.2 lh) (hhigh _ lh ht)

end RKResearch.Certified.RootedTreeHalfBank
