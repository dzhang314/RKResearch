module

import RKCert.ReviewedNative.SDIRKNextBushTransport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

open RKResearch FiniteRootedTree RKResearch.Certified.TwoDonorDense
open RKResearch.Certified.SDIRKNextBushTransport
open scoped Matrix FiniteRootedTree

#check @clockMoment_map
#check @cleared_nextBush_map_of_zero_moment
#check @exactOrder_map_of_zero_next_moment
#print axioms clockMoment_map
#print axioms cleared_nextBush_map_of_zero_moment
#print axioms exactOrder_map_of_zero_next_moment

private def sampleA : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i=j then 1 else if i=1 ∧ j=0 then -1 else 0

private def sampleB : Fin 2 → ℤ := Pi.single 1 1

/-- An actual integral method keeps exact order one in characteristic
two, where the cleared next-bush size is zero. -/
example : HasOrder 1 (sampleA.map (Int.castRingHom (ZMod 2)))
    (Int.castRingHom (ZMod 2) ∘ sampleB) ∧
    ¬HasOrder 2 (sampleA.map (Int.castRingHom (ZMod 2)))
      (Int.castRingHom (ZMod 2) ∘ sampleB) := by
  have hold : HasOrder 1 sampleA sampleB := by
    intro t ht
    cases t with
    | leaf => simp [Φ, factorial, sampleB, single_dotProduct]
    | butcherProduct t u =>
      have htpos := t.order.pos
      have hupos := u.order.pos
      have together : (t.order : ℕ)+(u.order : ℕ)≤1 := by
        simpa only [order, PNat.add_coe] using ht
      omega
  have zero : sampleB ⬝ᵥ clocks sampleA^1 = 0 := by
    rw [sampleB, single_dotProduct, one_mul, pow_one]
    norm_num [clocks, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sampleA]
  exact exactOrder_map_of_zero_next_moment (Int.castRingHom (ZMod 2)) hold zero
