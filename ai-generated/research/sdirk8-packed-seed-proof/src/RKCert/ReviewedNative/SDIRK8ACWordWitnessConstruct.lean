module

public import RKCert.ReviewedNative.SDIRK8ACWordWitnessConstructCore
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
namespace RKResearch.Certified.SDIRK8ACWordWitness

open IntegerPolyRootReplay
open IntegerPolyRootReplay.RationalResidue

def B {K : Type*} [Field K] (y : K) : Matrix (Fin 10) (Fin 10) K :=
  fun i j => qEval (rawBOf tableau i j) y

def b {K : Type*} [Field K] (y : K) : Fin 10 → K :=
  fun i => qEval (rawWeightOf tableau i) y

theorem B_lower {K : Type*} [Field K] (y : K) : (B y).IsLowerTriangular := by
  intro i j h
  have hij : i < j := h
  simp [B, rawBOf, ne_of_lt hij, not_lt.mpr hij.le,
    qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner]

theorem B_diagonal {K : Type*} [Field K] (y : K) (i : Fin 10) : B y i i = 1 := by
  rw [B, rawBOf, ite_eq_left (rfl : i = i)]
  exact (eval_one (K:=K) (x:=y))

end RKResearch.Certified.SDIRK8ACWordWitness
