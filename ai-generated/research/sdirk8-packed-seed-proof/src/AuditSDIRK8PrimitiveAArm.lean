module

public import AuditSDIRK8PrimitiveAArmPrefix

import RKCert.ReviewedNative.SDIRK8CenteredArmCircuit

@[expose] public section

/-! Attach the actual centered a clock to the primitive triple. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAArm

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

local instance (p : ZP) (env : List Value) (ops : List Op) (rows : List Row) :
    Decidable (traceOK p env ops rows) :=
  traceDecide p env ops rows

def suffixSeeds : List Value := (seeds ++ [differenceOut]) ++ [tripleOut]
def suffixOps : List Op := [.mul 3 5]
def suffixRows : List Row := [⟨armOut,armWitness⟩]

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem suffix_checked : traceOK P suffixSeeds suffixOps suffixRows := by
  decide +kernel

theorem eval_arm {K : Type*} [CommRing K] {x : K} (root : eval P x = 0) :
    armOut.read x =
      eval CenterAProduct.centerA x *
        ((((eval (CenterAProduct.fixedCenter 1) x)^2 - (eval CenterAProduct.centerA x)^2) *
          ((eval (CenterAProduct.fixedCenter 4) x)^2 - (eval CenterAProduct.centerA x)^2)) *
          ((eval (CenterAProduct.fixedCenter 7) x)^2 - (eval CenterAProduct.centerA x)^2)) := by
  have hv : PrimitiveAPairChain.variableLeaf.read x = (eval CenterAProduct.centerA x)^2 := by
    simpa only [PrimitiveAPairChain.variableLeaf, Value.read] using PrimitiveASquare.eval_square root
  have h := CenteredArm.tail_read root fixedSevenLeaf PrimitiveAPairChain.variableLeaf
    PrimitiveAPairChain.pairOut centerLeaf (⟨differenceOut,differenceWitness⟩ : Row)
    (⟨tripleOut,tripleWitness⟩ : Row) (⟨armOut,armWitness⟩ : Row)
    prefix_checked suffix_checked
  rw [center_read x, PrimitiveAPairChain.eval_pair root, fixed_seven_read x, hv] at h
  exact h

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAArm
