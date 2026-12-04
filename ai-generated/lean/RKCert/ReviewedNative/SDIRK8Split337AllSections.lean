module

public import RKCert.ReviewedNative.SDIRK8Split337FibreLift
public import RKCert.ReviewedNative.SDIRK8Split337PilotWhole
public import RKCert.ReviewedNative.SDIRK8Split337R253Low
public import RKCert.ReviewedNative.SDIRK8Split337R253High
public import RKCert.ReviewedNative.SDIRK8Split337R253Quad
public import RKCert.ReviewedNative.SDIRK8Split337R309Low
public import RKCert.ReviewedNative.SDIRK8Split337R309High
public import RKCert.ReviewedNative.SDIRK8Split337R309Quad
public import RKCert.ReviewedNative.SDIRK8Split337R152Low
public import RKCert.ReviewedNative.SDIRK8Split337R152High
public import RKCert.ReviewedNative.SDIRK8Split337R152Quad
public import RKCert.ReviewedNative.SDIRK8Split337R247Low
public import RKCert.ReviewedNative.SDIRK8Split337R247High
public import RKCert.ReviewedNative.SDIRK8Split337R247Quad
public import RKCert.ReviewedNative.SDIRK8Split337R275Low
public import RKCert.ReviewedNative.SDIRK8Split337R275High
public import RKCert.ReviewedNative.SDIRK8Split337R275Quad
public import RKCert.ReviewedNative.SDIRK8Split337R7Low
public import RKCert.ReviewedNative.SDIRK8Split337R7High
public import RKCert.ReviewedNative.SDIRK8Split337R7Quad
public import RKCert.ReviewedNative.SDIRK8Split337R331Low
public import RKCert.ReviewedNative.SDIRK8Split337R331High
public import RKCert.ReviewedNative.SDIRK8Split337R331Quad
public import RKCert.ReviewedNative.SDIRK8Split337R4Low
public import RKCert.ReviewedNative.SDIRK8Split337R4High
public import RKCert.ReviewedNative.SDIRK8Split337R4Quad
public import RKCert.ReviewedNative.SDIRK8Split337R165Low
public import RKCert.ReviewedNative.SDIRK8Split337R165High
public import RKCert.ReviewedNative.SDIRK8Split337R165Quad

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open RKResearch.Certified.Graded.NativePencilProjection
local instance : Fact (Nat.Prime 337) := ⟨by norm_num⟩

private theorem samples_253 (j : Fin 7) : f253.small (rawSamples 253 j)=f253.samples j := by
  fin_cases j
  · exact f253Sample0
  · exact f253Sample1
  · exact f253Sample2
  · exact f253Sample3
  · exact f253Sample4
  · exact f253Sample5
  · exact f253Sample6

private theorem quadratic_253 (j : Fin 3) : f253.small (quadraticParts 253 j)=f253.quadratic j := by
  fin_cases j
  · exact f253Part0
  · exact f253Part1
  · exact f253Part2

theorem f253_section : ((openingPoly 0).map (residueAt 253)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 0).map (residueAt 253)) ((normPoly (X:ℤ[X])).map (residueAt 253)) := by
  have unit : IsUnit ((303:ℤ):ResidueField) := IsUnit.of_mul_eq_one (109:ResidueField) (by decide)
  exact full_degree_and_coprime 0 f253 303 (by decide) unit (by decide)
    (f253.coprime samples_253 quadratic_253 f253Unit)

/-- Reuse the already checked degree-three arithmetic, without evaluating it again. -/
theorem f281_section : ((openingPoly 1).map (residueAt 281)).coeff 3≠0 ∧
    IsCoprime ((openingPoly 1).map (residueAt 281)) ((normPoly (X:ℤ[X])).map (residueAt 281)) := by
  have unit : IsUnit ((2:ℤ):ResidueField) := IsUnit.of_mul_eq_one (169:ResidueField) (by decide)
  exact full_degree_and_coprime 1 f281 2 (by decide) unit (by decide)
    (f281.coprime Pilot.sample_checked Pilot.quadratic_checked Pilot.computed_unit)

private theorem samples_309 (j : Fin 7) : f309.small (rawSamples 309 j)=f309.samples j := by
  fin_cases j
  · exact f309Sample0
  · exact f309Sample1
  · exact f309Sample2
  · exact f309Sample3
  · exact f309Sample4
  · exact f309Sample5
  · exact f309Sample6

private theorem quadratic_309 (j : Fin 3) : f309.small (quadraticParts 309 j)=f309.quadratic j := by
  fin_cases j
  · exact f309Part0
  · exact f309Part1
  · exact f309Part2

theorem f309_section : ((openingPoly 2).map (residueAt 309)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 2).map (residueAt 309)) ((normPoly (X:ℤ[X])).map (residueAt 309)) := by
  have unit : IsUnit ((117:ℤ):ResidueField) := IsUnit.of_mul_eq_one (265:ResidueField) (by decide)
  exact full_degree_and_coprime 2 f309 117 (by decide) unit (by decide)
    (f309.coprime samples_309 quadratic_309 f309Unit)

private theorem samples_152 (j : Fin 7) : f152.small (rawSamples 152 j)=f152.samples j := by
  fin_cases j
  · exact f152Sample0
  · exact f152Sample1
  · exact f152Sample2
  · exact f152Sample3
  · exact f152Sample4
  · exact f152Sample5
  · exact f152Sample6

private theorem quadratic_152 (j : Fin 3) : f152.small (quadraticParts 152 j)=f152.quadratic j := by
  fin_cases j
  · exact f152Part0
  · exact f152Part1
  · exact f152Part2

theorem f152_section : ((openingPoly 3).map (residueAt 152)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 3).map (residueAt 152)) ((normPoly (X:ℤ[X])).map (residueAt 152)) := by
  have unit : IsUnit ((196:ℤ):ResidueField) := IsUnit.of_mul_eq_one (239:ResidueField) (by decide)
  exact full_degree_and_coprime 3 f152 196 (by decide) unit (by decide)
    (f152.coprime samples_152 quadratic_152 f152Unit)

private theorem samples_247 (j : Fin 7) : f247.small (rawSamples 247 j)=f247.samples j := by
  fin_cases j
  · exact f247Sample0
  · exact f247Sample1
  · exact f247Sample2
  · exact f247Sample3
  · exact f247Sample4
  · exact f247Sample5
  · exact f247Sample6

private theorem quadratic_247 (j : Fin 3) : f247.small (quadraticParts 247 j)=f247.quadratic j := by
  fin_cases j
  · exact f247Part0
  · exact f247Part1
  · exact f247Part2

theorem f247_section : ((openingPoly 3).map (residueAt 247)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 3).map (residueAt 247)) ((normPoly (X:ℤ[X])).map (residueAt 247)) := by
  have unit : IsUnit ((200:ℤ):ResidueField) := IsUnit.of_mul_eq_one (214:ResidueField) (by decide)
  exact full_degree_and_coprime 3 f247 200 (by decide) unit (by decide)
    (f247.coprime samples_247 quadratic_247 f247Unit)

private theorem samples_275 (j : Fin 7) : f275.small (rawSamples 275 j)=f275.samples j := by
  fin_cases j
  · exact f275Sample0
  · exact f275Sample1
  · exact f275Sample2
  · exact f275Sample3
  · exact f275Sample4
  · exact f275Sample5
  · exact f275Sample6

private theorem quadratic_275 (j : Fin 3) : f275.small (quadraticParts 275 j)=f275.quadratic j := by
  fin_cases j
  · exact f275Part0
  · exact f275Part1
  · exact f275Part2

theorem f275_section : ((openingPoly 3).map (residueAt 275)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 3).map (residueAt 275)) ((normPoly (X:ℤ[X])).map (residueAt 275)) := by
  have unit : IsUnit ((283:ℤ):ResidueField) := IsUnit.of_mul_eq_one (156:ResidueField) (by decide)
  exact full_degree_and_coprime 3 f275 283 (by decide) unit (by decide)
    (f275.coprime samples_275 quadratic_275 f275Unit)

private theorem samples_7 (j : Fin 7) : f7.small (rawSamples 7 j)=f7.samples j := by
  fin_cases j
  · exact f7Sample0
  · exact f7Sample1
  · exact f7Sample2
  · exact f7Sample3
  · exact f7Sample4
  · exact f7Sample5
  · exact f7Sample6

private theorem quadratic_7 (j : Fin 3) : f7.small (quadraticParts 7 j)=f7.quadratic j := by
  fin_cases j
  · exact f7Part0
  · exact f7Part1
  · exact f7Part2

theorem f7_section : ((openingPoly 4).map (residueAt 7)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 4).map (residueAt 7)) ((normPoly (X:ℤ[X])).map (residueAt 7)) := by
  have unit : IsUnit ((55:ℤ):ResidueField) := IsUnit.of_mul_eq_one (288:ResidueField) (by decide)
  exact full_degree_and_coprime 4 f7 55 (by decide) unit (by decide)
    (f7.coprime samples_7 quadratic_7 f7Unit)

private theorem samples_331 (j : Fin 7) : f331.small (rawSamples 331 j)=f331.samples j := by
  fin_cases j
  · exact f331Sample0
  · exact f331Sample1
  · exact f331Sample2
  · exact f331Sample3
  · exact f331Sample4
  · exact f331Sample5
  · exact f331Sample6

private theorem quadratic_331 (j : Fin 3) : f331.small (quadraticParts 331 j)=f331.quadratic j := by
  fin_cases j
  · exact f331Part0
  · exact f331Part1
  · exact f331Part2

theorem f331_section : ((openingPoly 4).map (residueAt 331)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 4).map (residueAt 331)) ((normPoly (X:ℤ[X])).map (residueAt 331)) := by
  have unit : IsUnit ((296:ℤ):ResidueField) := IsUnit.of_mul_eq_one (263:ResidueField) (by decide)
  exact full_degree_and_coprime 4 f331 296 (by decide) unit (by decide)
    (f331.coprime samples_331 quadratic_331 f331Unit)

private theorem samples_4 (j : Fin 7) : f4.small (rawSamples 4 j)=f4.samples j := by
  fin_cases j
  · exact f4Sample0
  · exact f4Sample1
  · exact f4Sample2
  · exact f4Sample3
  · exact f4Sample4
  · exact f4Sample5
  · exact f4Sample6

private theorem quadratic_4 (j : Fin 3) : f4.small (quadraticParts 4 j)=f4.quadratic j := by
  fin_cases j
  · exact f4Part0
  · exact f4Part1
  · exact f4Part2

theorem f4_section : ((openingPoly 5).map (residueAt 4)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 5).map (residueAt 4)) ((normPoly (X:ℤ[X])).map (residueAt 4)) := by
  have unit : IsUnit ((314:ℤ):ResidueField) := IsUnit.of_mul_eq_one (293:ResidueField) (by decide)
  exact full_degree_and_coprime 5 f4 314 (by decide) unit (by decide)
    (f4.coprime samples_4 quadratic_4 f4Unit)

private theorem samples_165 (j : Fin 7) : f165.small (rawSamples 165 j)=f165.samples j := by
  fin_cases j
  · exact f165Sample0
  · exact f165Sample1
  · exact f165Sample2
  · exact f165Sample3
  · exact f165Sample4
  · exact f165Sample5
  · exact f165Sample6

private theorem quadratic_165 (j : Fin 3) : f165.small (quadraticParts 165 j)=f165.quadratic j := by
  fin_cases j
  · exact f165Part0
  · exact f165Part1
  · exact f165Part2

theorem f165_section : ((openingPoly 5).map (residueAt 165)).coeff 5≠0 ∧
      IsCoprime ((openingPoly 5).map (residueAt 165)) ((normPoly (X:ℤ[X])).map (residueAt 165)) := by
  have unit : IsUnit ((321:ℤ):ResidueField) := IsUnit.of_mul_eq_one (21:ResidueField) (by decide)
  exact full_degree_and_coprime 5 f165 321 (by decide) unit (by decide)
    (f165.coprime samples_165 quadratic_165 f165Unit)

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
