module

public import Init

public section

namespace EndpointMomentReceipt

def natRat (n : Nat) : Rat := Rat.ofInt (Int.ofNat n)

/-- Finite normalized low moments at the two new endpoint columns.
    The original-tree and real existence theorems are not formalized here. -/
theorem newOriginDefects :
    (List.range 4).map (fun j => (1:Rat)/2 + (0:Rat)^j/2 - 1/natRat (j+1)) =
      [0,0,1/6,1/4] := by
  decide +kernel

theorem newTerminalDefects :
    (List.range 4).map (fun j => (0:Rat)^j*0 - (0:Rat)^(j+1)/natRat (j+1)) =
      [0,0,0,0] := by
  decide +kernel

/-- Coefficients after scaling each final proper integral to [0,1].
    They make the displayed normalized y and z formulas exact. -/
theorem properPrimitiveIntegrals :
    ([(1:Rat)/3-1/2, -(1/4-1/3), 1/3-1/2] : List Rat) =
       [-1/6,1/12,-1/6] ∧
    ([-(1:Rat)/3+1/2, 1/4-1/3] : List Rat) = [1/6,-1/12] := by
  decide +kernel

#print axioms newOriginDefects
#print axioms newTerminalDefects
#print axioms properPrimitiveIntegrals

end EndpointMomentReceipt
