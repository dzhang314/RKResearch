module

public import Init

@[expose] public section

namespace RKCert.DIRK13ForwardRadau

def coeff : List Int := [7, -168, 1260, -4200, 6930, -5544, 1716]

noncomputable def moment (j : Nat) : Int :=
  (coeff.zipIdx.map fun (a, k) => a * ((360360 : Int) / Int.ofNat (j+k+2))).sum

/-- 360360 is divisible by every denominator 2 through 13. -/
theorem commonDenominator : ((List.range 12).map fun j => 360360 % (j+2)) = List.replicate 12 0 := by decide

/-- The forward origin-anchored degree-seven Radau polynomial has
zero ordinary moments through degree five, at exactly the paid 7+5 cut. -/
theorem paidMoments : (List.range 6).map moment = [0,0,0,0,0,0] := by decide

end RKCert.DIRK13ForwardRadau
