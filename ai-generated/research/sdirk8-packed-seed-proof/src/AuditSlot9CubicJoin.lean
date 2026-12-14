module

public import AuditSlot9Horner
public import AuditSDIRK8CondensedCubic
import all AuditSDIRK8CondensedCubic
import all AuditSDIRK8DefectCubic
import Mathlib.Tactic.Ring

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.CondensedCubic

open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open RKResearch.Certified.IntegerPolyRootReplay
open ConstructorInternal (clocks ell vecAt)
open IntegerGuard (D ad atClock)

private theorem clock9_read {K : Type*} [CommRing K] (y : K) :
    Slot9Horner.clock.read y = eval (atClock 9) y := by
  have eqp : IntegerPolyRootReplay.scale Slot9Horner.clock.content
      Slot9Horner.clock.residue = atClock 9 := by decide +kernel
  rw [ScaledResidueChain.Value.read, eqp]

/-- The shared cubic coefficients required by the packed physical read.
The condition is separated from the closed Horner proof so the same
coefficient certificate can serve each physical clock. -/
def slot9CubicCoefficients {K : Type*} [CommRing K] (y : K) : Prop :=
  let d : K := D
  let k := CondensedK.clearedK.read y
  let l0 := headL y 0
  let l1 := headL y 1
  let l2 := headL y 2
  let r := 54*(18*clearedN y*headL y 3 -
    PrimitiveF.ellValue.read y * quadratic d l0 l1 l2 (eval ad y))
  (Slot9Horner.taps[0]'(by decide)).1.read y = k*((140*l0+140*l1+44*l2)*d^2)-28*d^3*r ∧
  (Slot9Horner.taps[1]'(by decide)).1.read y = -k*((55*l0+160*l1+55*l2)*d)+39*d^2*r ∧
  (Slot9Horner.taps[2]'(by decide)).1.read y = k*(5*l0+20*l1+11*l2)-12*d*r ∧
  (Slot9Horner.taps[3]'(by decide)).1.read y = r

/-- One semantic identification for every clock using the shared taps. -/
theorem sharedCubicRead {K : Type*} [CommRing K] {y : K}
    (hc : slot9CubicCoefficients y) (t : K) :
    ScaledHornerObservation.read t y Slot9Horner.taps = scaledCubicRead y t := by
  rcases hc with ⟨h0,h1,h2,h3⟩
  have hh :
      ScaledHornerObservation.read t y Slot9Horner.taps =
        (Slot9Horner.taps[0]'(by decide)).1.read y +
        t*((Slot9Horner.taps[1]'(by decide)).1.read y +
        t*((Slot9Horner.taps[2]'(by decide)).1.read y +
        t*((Slot9Horner.taps[3]'(by decide)).1.read y + t*0))) := by rfl
  rw [hh, h0, h1, h2, h3, mul_zero, add_zero]
  unfold scaledCubicRead
  rw [cubic_horner]

/-- Fixed reflections have identical clock content. Reuse the tap list,
common content and scale proof; only the packed observation changes. -/
theorem fixedPackedRead {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (hc : slot9CubicCoefficients y) (i : Fin 10)
    (t out : ScaledResidueChain.Value) (k : Int) (q : ZP)
    (same : t.content = Slot9Horner.clock.content)
    (clockRead : t.read y = eval (atClock i.val) y)
    (outScale : out.content = Slot9Horner.g*k)
    (paid : PackedExprObservation.check 1280 P
      (ScaledHornerObservation.expr t.residue Slot9Horner.taps) q out.residue k) :
    out.read y = scaledCubicRead y (eval (atClock i.val) y) := by
  have hs : ScaledHornerObservation.scalesOK t.content Slot9Horner.g 0 Slot9Horner.taps := by
    rw [same]
    exact Slot9Horner.scales
  rw [ScaledHornerObservation.eval_packed root t out Slot9Horner.g k Slot9Horner.taps
    1280 q hs outScale paid, clockRead]
  exact sharedCubicRead hc _

theorem slot9CubicRead {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (hc : slot9CubicCoefficients y) :
    Slot9Horner.out.read y = scaledCubicRead y (eval (atClock 9) y) :=
  fixedPackedRead root hc 9 Slot9Horner.clock Slot9Horner.out Slot9Horner.k
    Slot9Horner.quotient rfl (clock9_read y) rfl Slot9Horner.packed

theorem slot9CubicSemantic {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (hc : slot9CubicCoefficients y) :
    Slot9Horner.out.read y =
      29160*headScale K*(D : K)^6*(qEval ell y*vanishing 1 (qEval aSeed y))*
        (selectedDefectNumerator y).eval (qEval (vecAt clocks 9) y) :=
  (slot9CubicRead root hc).trans (eval_scaledCubicRead_atClock root (9 : Fin 10))

#print axioms slot9CubicSemantic
end RKResearch.Certified.SDIRK8ACWordWitness.CondensedCubic
