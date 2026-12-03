module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalEliminants
public import RKCert.ReviewedNative.IntegerBivariateCircuitGrid
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Common orientation of the three paid two-site matrices. On the signed
end the central clock is reflected and opposite parities change sign.
The simultaneous row and column signs do not change the determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes
variable {K : Type*} [Field K]

inductive Kind where | hop | mass | clock

def kindWord (g : K) : Kind → List (Letter K)
  | .hop => [.hop g]
  | .mass => []
  | .clock => [.mark 0]

def signCell (i j : Bool) (z : K) := if i = j then z else -z

def litCell (front : Bool) (g t u a : K) (k : Kind) : Two K := fun i j =>
  let q := if front then 1-a else a
  let m := orientedTable front g t u q
  match front,k with
  | true,k => 40320*m (kindWord g k) i j
  | false,.clock => signCell i j (40320*(m [] i j - m [.mark 0] i j))
  | false,k => signCell i j (40320*m (kindWord g k) i j)

def matrixGate (m : Kind → Two K) : GateId → K
  | .strict => detTwo (m .hop)
  | .mass => polar (m .mass) (m .hop)
  | .clock => polar (m .clock) (m .hop)

def twoPoint (m₀ m₁ : Kind → Two K) (i j : GateId) :=
  matrixGate m₁ i * matrixGate m₀ j - matrixGate m₁ j * matrixGate m₀ i

def adjusted (front : Bool) (g t u a : K) (i : GateId) :=
  match front,i with
  | true,i => gateAt i true g t u (1-a)
  | false,.clock => gateAt .mass false g t u a - gateAt .clock false g t u a
  | false,i => gateAt i false g t u a

theorem gate_is_original (front : Bool) (g t u a : K) (i : GateId) :
    matrixGate (litCell front g t u a) i = (40320:K)^2 * adjusted front g t u a i := by
  cases front <;> cases i <;>
    simp [matrixGate,litCell,signCell,kindWord,adjusted,gateAt,detTwo,polar] <;> ring

theorem twoPoint_original_zero {front : Bool} {g t u : K}
    (h : ∀ i j,eliminant i j front g t u = 0) (i j : GateId) :
    twoPoint (litCell front g t u 0) (litCell front g t u 1) i j = 0 := by
  have e (i j : GateId) :
      gateAt i front g t u 1 * gateAt j front g t u 0 -
      gateAt j front g t u 1 * gateAt i front g t u 0 = 0 := by
    calc
      _ = eliminant i j front g t u := by unfold eliminant; ring
      _ = 0 := h i j
  cases front with
  | true =>
    simp only [twoPoint,gate_is_original,adjusted,sub_self,sub_zero]
    linear_combination -(40320:K)^4 * e i j
  | false =>
    cases i <;> cases j <;> simp only [twoPoint,gate_is_original,adjusted]
    · ring
    · linear_combination (40320:K)^4 * e .strict .mass
    · linear_combination (40320:K)^4 * e .strict .mass - (40320:K)^4 * e .strict .clock
    · linear_combination (40320:K)^4 * e .mass .strict
    · ring
    · linear_combination -(40320:K)^4 * e .mass .clock
    · linear_combination (40320:K)^4 * e .mass .strict - (40320:K)^4 * e .clock .strict
    · linear_combination -(40320:K)^4 * e .clock .mass
    · ring

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
