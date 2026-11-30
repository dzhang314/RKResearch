module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.PNat.Basic

/-! # The minimum stage count for explicit Runge–Kutta order eleven

The statement uses the ordinary rooted-tree order conditions for general
first-order ODEs. Trees are represented with an ordering of the children;
the conditions quantify over every such representative. The Butcher product
`base ◂ branch` attaches the root of `branch` as a child of the root of `base`.
The factorial is the product of all rooted-subtree sizes.
-/

public section

namespace RKResearch

/-- Finite rooted trees, represented with an ordering of the children. -/
inductive FiniteRootedTree where
  | leaf
  | butcherProduct (base branch : FiniteRootedTree)

namespace FiniteRootedTree

scoped infix:70 " ◂ " => butcherProduct

/-- The rooted sum identifies the roots of two trees and retains the children of both. -/
@[expose, simp] def rootedSum (t : FiniteRootedTree) :
    FiniteRootedTree → FiniteRootedTree
  | leaf => t
  | base ◂ branch => rootedSum t base ◂ branch

scoped infixl:65 " # " => rootedSum

/-- The number of vertices of a rooted tree. -/
@[expose, simp] def order : FiniteRootedTree → ℕ+
  | leaf => 1
  | base ◂ branch => base.order + branch.order

/-- The product of the tree factorials of the subtrees attached to the root. -/
@[expose, simp] def forestFactorial : FiniteRootedTree → ℕ+
  | leaf => 1
  | base ◂ branch => base.forestFactorial * (branch.order * branch.forestFactorial)

/-- The product, over all vertices, of the sizes of the subtrees rooted there. -/
@[expose, simp] def factorial (t : FiniteRootedTree) : ℕ+ :=
  t.order * t.forestFactorial

end FiniteRootedTree

open FiniteRootedTree
open scoped Matrix

section Weights

variable {ι R : Type _} [Fintype ι] [CommSemiring R]

/-- The Butcher weight vector of a tree for the stage matrix `A`. -/
@[expose, simp] def Φ : FiniteRootedTree → Matrix ι ι R → ι → R
  | leaf, _ => 1
  | base ◂ branch, A => Φ base A * (A *ᵥ Φ branch A)

/-- The ordinary rooted-tree order conditions through order `p`, after clearing
the tree factorial in each condition. -/
@[expose] def HasOrder (p : ℕ) (A : Matrix ι ι R) (b : ι → R) : Prop :=
  ∀ t : FiniteRootedTree, t.order ≤ p → (t.factorial : R) * (b ⬝ᵥ Φ t A) = 1

end Weights

/-- The stage matrix is strictly lower triangular: its diagonal and all
entries above it are zero. -/
@[expose] def ERK {ι R : Type _} [LinearOrder ι] [Zero R]
    (A : Matrix ι ι R) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → A i j = 0

end RKResearch

/-- Every real explicit tableau satisfying all order conditions through
eleven has at least seventeen stages. No sign, node, or simplifying
assumptions are imposed. -/
theorem erk_order_eleven_lower (s : ℕ) (A : Matrix (Fin s) (Fin s) ℝ)
    (b : Fin s → ℝ) (hA : RKResearch.ERK A)
    (h : RKResearch.HasOrder 11 A b) : 17 ≤ s := by
  sorry

/-- A strictly explicit real seventeen-stage tableau attains order eleven
and fails at least one order-twelve condition. -/
theorem erk_order_eleven_attained :
    ∃ (A : Matrix (Fin 17) (Fin 17) ℝ) (b : Fin 17 → ℝ),
      RKResearch.ERK A ∧ RKResearch.HasOrder 11 A b ∧
        ¬ RKResearch.HasOrder 12 A b := by
  sorry
