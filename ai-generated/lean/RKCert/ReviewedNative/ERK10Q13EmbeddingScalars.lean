module

public import Init

@[expose] public section
namespace RKCert.ReviewedNative.ERK10Q13EmbeddingScalars

private def cubic (x : Int) : Int :=
  -3659399553600648936 + 64131778385784606444*x -
    55436012035428200250*x^2 - 15155081710101550325*x^3

theorem simpleTauRoot :
    cubic 0 % 13 = 0 ∧ (64131778385784606444 : Int) % 13 ≠ 0 ∧
      (-15155081710101550325 : Int) % 13 ≠ 0 := by decide +kernel

theorem irreducibleCubicResidues11 :
    (∀ r : Fin 11, cubic r.val % 11 ≠ 0) ∧
    (-15155081710101550325 : Int) % 11 ≠ 0 := by decide +kernel

theorem independentNormSquareObstructions :
    (∀ r : Fin 11, r.val^2 % 11 ≠ 6 ∧ r.val^2 % 11 ≠ 10) ∧
    (∀ r : Fin 19, r.val^2 % 19 ≠ 15) := by decide +kernel

theorem simpleInnerRootPair :
    (7^2+6*7 : Nat) % 13 = 0 ∧ (2*7+6 : Nat) % 13 ≠ 0 ∧
      (6 : Nat) % 13 ≠ 0 := by decide +kernel

theorem simpleHeadRootPair :
    (3^2+10*3 : Nat) % 13 = 0 ∧ (2*3+10 : Nat) % 13 ≠ 0 ∧
      (10 : Nat) % 13 ≠ 0 := by decide +kernel

/-- The repeated nonzero residue modulo 13 cannot lift to modulo 169. -/
theorem onlyTauClassMod169 :
    ∀ r : Fin 169, cubic r.val % 169 = 0 → r.val = 0 := by decide +kernel

#print axioms simpleTauRoot
#print axioms irreducibleCubicResidues11
#print axioms independentNormSquareObstructions
#print axioms simpleInnerRootPair
#print axioms simpleHeadRootPair
#print axioms onlyTauClassMod169
end RKCert.ReviewedNative.ERK10Q13EmbeddingScalars
