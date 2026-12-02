module

public import RKCert.ReviewedNative.QuadraticPairStageMatrices
public import RKCert.ReviewedNative.TreeOrderEquiv
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Chronological numbering of three singletons and five two-clock pairs.
The two entries of each pair are unordered before its roots are selected;
there is no cross-pair clock distinctness assumption. -/
namespace RKResearch.Certified.SDIRK9ThirteenPhysicalLayout

open QuadraticPairStage BlockStrictConjugation TreeOrderEquiv
open scoped Matrix

abbrev Site := Slot (Fin 3) (Fin 5)

def site (i : Fin 13) : Site :=
  ![Sum.inl 0,.inr (0,false),.inr (0,true),.inr (1,false),.inr (1,true),.inl 1,
    .inr (2,false),.inr (2,true),.inr (3,false),.inr (3,true),.inr (4,false),
    .inr (4,true),.inl 2] i

def ordinal : Site → Fin 13
  | .inl j => ![0,5,12] j
  | .inr (k,b) => if b then ![2,4,7,9,11] k else ![1,3,6,8,10] k

def physicalOrder : Fin 13 ≃ Site where
  toFun := site
  invFun := ordinal
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def level : Fin 3⊕Fin 5 → Nat
  | .inl j => ![0,3,7] j
  | .inr k => ![1,2,4,5,6] k

def height (i : Fin 13) := level (component (site i))

theorem monotone_height : Monotone height := by decide +kernel

variable {F : Type*} [Field F]

def literalA (u v : Fin 5→F) (g : F) (N : Matrix Site Site F) : Matrix (Fin 13) (Fin 13) F :=
  (tableau g (evaluation u v) N (interpolation u v)).submatrix physicalOrder physicalOrder

def literalB (u v : Fin 5→F) (w : Site→F) : Fin 13→F :=
  (w ᵥ* interpolation u v) ∘ physicalOrder

theorem literal_diagonal (u v : Fin 5→F) (g : F) (N : Matrix Site Site F)
    (hs : strict (fun i => level (component i)) N) (i : Fin 13) : literalA u v g N i i=g :=
  tableau_diagonal _ _ _ _ _ (evaluation_block level u v) hs (interpolation_block level u v) _

theorem literal_strict_above (u v : Fin 5→F) (g : F) (N : Matrix Site Site F)
    (hs : strict (fun i => level (component i)) N) {i j : Fin 13} (h : i<j) :
    literalA u v g N i j=0 :=
  tableau_above _ _ _ _ _ (evaluation_block level u v) hs (interpolation_block level u v)
    (physicalOrder.injective.ne h.ne) (monotone_height h.le)

theorem literal_order (u v : Fin 5→F) (g : F) (N : Matrix Site Site F) (w : Site→F) (n : Nat) :
    HasOrder n (literalA u v g N) (literalB u v w) ↔
      HasOrder n (tableau g (evaluation u v) N (interpolation u v)) (w ᵥ* interpolation u v) :=
  order_iff physicalOrder _ _ _

end RKResearch.Certified.SDIRK9ThirteenPhysicalLayout
