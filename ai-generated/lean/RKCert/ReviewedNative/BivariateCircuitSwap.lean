module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.Kronecker

open Graded.DepthNine.RegularClock.KroneckerSource

/-- Swap the evaluated variables of a circuit without expanding products
into coefficient arrays. -/
def swapCircuit : Circuit → Circuit
  | .atom p => nestedC .y (p.map intC)
  | .y => .atom [0,1]
  | .add p q => .add (swapCircuit p) (swapCircuit q)
  | .sub p q => .sub (swapCircuit p) (swapCircuit q)
  | .mul p q => .mul (swapCircuit p) (swapCircuit q)

private theorem swap_atom {R : Type*} [CommRing R] (x y : R) (p : ZP) :
    value x y (nestedC .y (p.map intC))=IntegerPolyRootReplay.eval p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change value x y (intC a)+y*value x y (nestedC .y (p.map intC))=
      (a:R)+y*IntegerPolyRootReplay.eval p y
    rw [intC_value,ih]

theorem swapCircuit_read {R : Type*} [CommRing R] (x y : R) (p : Circuit) :
    value x y (swapCircuit p)=value y x p := by
  induction p with
  | atom a => exact swap_atom x y a
  | y => simp [swapCircuit,value,IntegerPolyRootReplay.eval]
  | add a b h k => exact congrArg₂ (fun a b : R => a+b) h k
  | sub a b h k => exact congrArg₂ (fun a b : R => a-b) h k
  | mul a b h k => exact congrArg₂ (fun a b : R => a*b) h k

end RKResearch.Certified.IntegerPolyRootReplay.Kronecker
