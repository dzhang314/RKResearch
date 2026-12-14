module

public import RKCert.ReviewedNative.PackedExprObservation
public import RKCert.ReviewedNative.SDIRK8Q4CenteredMomentData
public import AuditSDIRK8PrimitiveASquare

@[expose] public section

/-! First small observation for the grouped F packet. Label 4 omits m,
so this read uses only the already checked centered-a square. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF

open IntegerPolyRootReplay

def fixedSq (j : Int) : ZP := [j*j, -(2*j), 1]

def fixedE₁ : ZP := add (add (fixedSq 26) (fixedSq 104)) (fixedSq 182)

def fixedE₂ : ZP :=
  add (add (mul (fixedSq 26) (fixedSq 104)) (mul (fixedSq 26) (fixedSq 182)))
    (mul (fixedSq 104) (fixedSq 182))

def fixedE₃ : ZP := mul (mul (fixedSq 26) (fixedSq 104)) (fixedSq 182)

def movingA : ZP :=
  add (sub (scale 35 (shift [1] 8)) (scale 45 (shift fixedE₁ 6)))
    (sub (scale 63 (shift fixedE₂ 4)) (scale 105 (shift fixedE₃ 2)))

def movingB : ZP :=
  add (sub (scale 45 (shift [1] 6)) (scale 63 (shift fixedE₁ 4)))
    (sub (scale 105 (shift fixedE₂ 2)) (scale 315 fixedE₃))

def squareAContent : Int :=
  PrimitiveASquare.inputContent * PrimitiveASquare.inputContent * PrimitiveASquare.localContent

def q4Expr : Packing.Expr :=
  .plus
    (.minus (.coeff (Int.ofNat IntegerGuard.Dlambda) (.atom movingA))
      (.coeff Q4Data.tap (.times (.atom PrimitiveASquare.primitiveSquare) (.atom movingB))))
    (.coeff (80640 * 13^8) (.atom IntegerGuard.ld))

set_option exponentiation.threshold 960 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem q4_checked :
    PackedExprObservation.check 960 P q4Expr Q4Data.quotient Q4Data.residue Q4Data.localScale := by
  unfold PackedExprObservation.check
  decide +kernel

/-- Restore the centered square scale in the moving moment. This
assertion is separate from the polynomial quotient calculation. -/
theorem q4_tap_scale_checked :
    (Int.ofNat (IntegerGuard.D/13))^2 * Q4Data.tap =
      Int.ofNat IntegerGuard.Dlambda * squareAContent := by
  decide +kernel

theorem eval_q4_normalized {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    ((Int.ofNat IntegerGuard.Dlambda : Int) : K) * eval movingA y -
      (Q4Data.tap : K) * (eval PrimitiveASquare.primitiveSquare y * eval movingB y) +
      (((80640 * 13^8 : Int) : K) * eval IntegerGuard.ld y) =
      (Q4Data.localScale : K) * eval Q4Data.residue y := by
  simpa only [q4Expr, Packing.read] using PackedExprObservation.eval_at_root root q4_checked

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF
