module

public import RKCert.ReviewedNative.SDIRK8Split337PilotSampleSix
public import RKCert.ReviewedNative.SDIRK8Split337PilotQuadraticTwo
public import RKCert.ReviewedNative.SDIRK8Split337PilotInverse
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337.Pilot

open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

set_option maxRecDepth 2048 in
theorem sample_checked (j : Fin 7) : small (rawSamples 281 j)=samples j := by
  fin_cases j
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact sampleSix

set_option maxRecDepth 2048 in
theorem quadratic_checked (i : Fin 3) : small (quadraticParts 281 i)=quadratic i := by
  fin_cases i
  · decide
  · decide
  · exact quadraticTwo

theorem inverse_at_root {K : Type*} [Field K] (char : (337:K)=0) (u : K)
    (root : IntegerPolyRootReplay.eval opener u=0) :
    IntegerPolyRootReplay.eval inverse u*Legendre.FullFourth.norm (281:K) u u=1 := by
  have hchar : ((337:ℤ):K)=0 := by simpa only [Int.cast_ofNat] using char
  have p (j : Fin 7) : IntegerPolyRootReplay.eval (samples j) u=Packing.read u (rawSamples 281 j) := by
    have h := SmallResidue.correct 337 hchar root 3 (rawSamples 281 j)
    change IntegerPolyRootReplay.eval (small (rawSamples 281 j)) u=_ at h
    rw [sample_checked] at h
    exact h
  have q (i : Fin 3) : IntegerPolyRootReplay.eval (quadratic i) u=Packing.read u (quadraticParts 281 i) := by
    have h := SmallResidue.correct 337 hchar root 3 (quadraticParts 281 i)
    change IntegerPolyRootReplay.eval (small (quadraticParts 281 i)) u=_ at h
    rw [quadratic_checked] at h
    exact h
  have cf (i : Fin 7) :
      Packing.read u (recoveredCoefficient (fun j=>.atom (samples j)) i)=
        Packing.read u (recoveredCoefficient (rawSamples 281) i) := by
    simp only [recoveredCoefficient,Packing.read,Section3.sum_value,p]
  have this : Packing.read u normRead=Packing.read u (nativeExpr 281) := by
    simp only [normRead,nativeExpr,Section3.normExpr,Packing.read,Section3.power_read,Section3.side_value,q,cf]
  have actual : Packing.read u normRead=Legendre.FullFourth.norm (281:K) u u := by
    simpa only [Int.cast_ofNat] using this.trans (nativeExpr_value char 281 u)
  have h := SmallResidue.correct 337 hchar root 3 (.times (.atom inverse) normRead)
  change IntegerPolyRootReplay.eval (small (.times (.atom inverse) normRead)) u=_ at h
  rw [computed_unit] at h
  have one : IntegerPolyRootReplay.eval [1] u=(1:K) := by
    simp only [IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  rw [one] at h
  change (1:K)=IntegerPolyRootReplay.eval inverse u*Packing.read u normRead at h
  rw [actual] at h
  exact h.symm

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337.Pilot
