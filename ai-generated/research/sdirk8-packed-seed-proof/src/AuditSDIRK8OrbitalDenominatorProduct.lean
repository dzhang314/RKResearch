module

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open scoped BigOperators

/-- The first five nodal derivatives of a reflected ten-clock list, grouped
by reflection orbits. The three fixed-head edges and the seven other edges
remain visible as separate factors. No distinctness or field assumption. -/
theorem mirrored_head_orbital_product {K : Type*} [CommRing K]
    (X : Fin 5 → K) (Z : K) :
    let t := fun i => 2*X i-Z
    let v := fun i => (t i)^2
    (4 : K)^20 *
      (∏ i : Fin 5, t i *
        ∏ j : Fin 5, if i = j then 1 else (X i-X j)*(X i+X j-Z)) =
      (∏ i : Fin 5, t i) *
        (((v 0-v 1)*(v 0-v 2)*(v 1-v 2)) *
          (((v 0-v 3)*(v 1-v 3)*(v 2-v 3)) *
            ((v 0-v 4)*(v 1-v 4)*(v 2-v 4)) * (v 3-v 4)))^2 := by
  dsimp only
  let t := fun i : Fin 5 => 2*X i-Z
  let v := fun i : Fin 5 => (t i)^2
  let f := fun i j : Fin 5 => (X i-X j)*(X i+X j-Z)
  change (4 : K)^20 * (∏ i : Fin 5, t i * ∏ j : Fin 5, if i = j then 1 else f i j) =
    (∏ i : Fin 5, t i) *
      (((v 0-v 1)*(v 0-v 2)*(v 1-v 2)) *
        (((v 0-v 3)*(v 1-v 3)*(v 2-v 3)) *
          ((v 0-v 4)*(v 1-v 4)*(v 2-v 4)) * (v 3-v 4)))^2
  have hpair (i j : Fin 5) : v i-v j = 4*f i j := by
    dsimp only [v, t, f]
    ring
  have hweight (i : Fin 5) :
      (∏ j : Fin 5, if i = j then (1 : K) else 4) = 4^4 := by
    fin_cases i <;> norm_num [Fin.prod_univ_succ]
  have hrow (i : Fin 5) :
      (∏ j : Fin 5, if i = j then 1 else v i-v j) =
        (4 : K)^4 * (∏ j : Fin 5, if i = j then 1 else f i j) := by
    have hterm (j : Fin 5) :
        (if i = j then 1 else v i-v j) =
          (if i = j then 1 else 4) * (if i = j then 1 else f i j) := by
      by_cases hij : i = j <;> simp [hij, hpair]
    calc
      _ = ∏ j : Fin 5, (if i = j then 1 else 4) * (if i = j then 1 else f i j) :=
        Finset.prod_congr rfl (fun j _ => hterm j)
      _ = _ := by rw [Finset.prod_mul_distrib, hweight i]
  have hsign (w : Fin 5 → K) :
      (∏ i : Fin 5, ∏ j : Fin 5, if i = j then 1 else w i-w j) =
        (((w 0-w 1)*(w 0-w 2)*(w 1-w 2)) *
          (((w 0-w 3)*(w 1-w 3)*(w 2-w 3)) *
            ((w 0-w 4)*(w 1-w 4)*(w 2-w 4)) * (w 3-w 4)))^2 := by
    norm_num [Fin.prod_univ_succ]
    rw [← neg_sub (w 0) (w 1), ← neg_sub (w 0) (w 2),
      ← neg_sub (w 0) (w 3), ← neg_sub (w 0) (w 4),
      ← neg_sub (w 1) (w 2), ← neg_sub (w 1) (w 3), ← neg_sub (w 1) (w 4),
      ← neg_sub (w 2) (w 3), ← neg_sub (w 2) (w 4), ← neg_sub (w 3) (w 4)]
    simp only [mul_neg, neg_mul, neg_neg, pow_two]
    generalize w (0 : Fin 5) = w0, w (1 : Fin 5) = w1, w (2 : Fin 5) = w2,
      w (3 : Fin 5) = w3, w (4 : Fin 5) = w4
    generalize w0-w1 = d01, w0-w2 = d02, w0-w3 = d03, w0-w4 = d04,
      w1-w2 = d12, w1-w3 = d13, w1-w4 = d14, w2-w3 = d23, w2-w4 = d24,
      w3-w4 = d34
    ring
  calc
    _ = ∏ i : Fin 5, (4 : K)^4 * (t i * ∏ j : Fin 5, if i = j then 1 else f i j) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, Nat.reduceMul]
    _ = ∏ i : Fin 5, t i * (∏ j : Fin 5, if i = j then 1 else v i-v j) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hrow i]
      ac_rfl
    _ = _ := by rw [Finset.prod_mul_distrib, hsign v]

end RKResearch.Certified.SDIRK8ACWordWitness
