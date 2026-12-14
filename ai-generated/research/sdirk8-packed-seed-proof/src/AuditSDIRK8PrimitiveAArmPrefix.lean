module

public import RKCert.ReviewedNative.SDIRK8PrimitiveAArmData
public import AuditSDIRK8PrimitiveAPairChain

@[expose] public section

/-! Complete the primitive centered-a triple, using the paid first pair. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAArm

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

local instance (p : ZP) (env : List Value) (ops : List Op) (rows : List Row) :
    Decidable (traceOK p env ops rows) :=
  traceDecide p env ops rows

def fixedSevenLeaf : Value :=
  ⟨(Int.ofNat (IntegerGuard.D / 13))^2, [33124, -364, 1]⟩

def centerLeaf : Value :=
  ⟨PrimitiveASquare.inputContent, PrimitiveASquare.primitiveInput⟩

def seeds : List Value :=
  [fixedSevenLeaf, PrimitiveAPairChain.variableLeaf, PrimitiveAPairChain.pairOut, centerLeaf]

def prefixOps : List Op := [.lin 0 1 1 (-1), .mul 2 4]

def prefixRows : List Row := [⟨differenceOut,differenceWitness⟩, ⟨tripleOut,tripleWitness⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem fixed_seven_coefficients :
    scale fixedSevenLeaf.content fixedSevenLeaf.residue = CenterAProduct.fixedSquare 7 := by
  decide +kernel

theorem fixed_seven_read {K : Type*} [CommRing K] (x : K) :
    fixedSevenLeaf.read x = (eval (CenterAProduct.fixedCenter 7) x)^2 := by
  rw [Value.read, fixed_seven_coefficients, CenterAProduct.fixedSquare, eval_mul, pow_two]

theorem center_read {K : Type*} [CommRing K] (x : K) :
    centerLeaf.read x = eval CenterAProduct.centerA x := by
  simpa only [centerLeaf, Value.read] using
    congrArg (fun p => eval p x) PrimitiveASquare.input_reassembled

set_option exponentiation.threshold 1408 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem prefix_checked : traceOK P seeds prefixOps prefixRows := by
  decide +kernel

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAArm
