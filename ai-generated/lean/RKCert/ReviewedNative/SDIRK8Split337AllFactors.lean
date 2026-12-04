module

public import RKCert.ReviewedNative.SDIRK8Split337DiagonalSplit
public import RKCert.ReviewedNative.SDIRK8Split337AllSections

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open RKResearch.Certified.Graded.NativePencilProjection
local instance : Fact (Nat.Prime 337) := ⟨by norm_num⟩

namespace Factor0

private def roots : Fin 1→ℤ := ![253]

private theorem leading : residueMap (diagonalPoly 0).leadingCoeff≠0 := by
  have h := diagonal_leading 0 1 (by decide) (by decide)
  rw [h]
  decide

private theorem split : (diagonalPoly 0).map residueMap=C (4:ResidueField)*∏j,(X-C (roots j:ResidueField)) := by
  have h := modular_split 0 roots 4 (by decide)
  simpa only [Int.cast_ofNat] using h

private theorem section_complete (j : Fin 1) :
    ((openingPoly 0).map (residueAt (roots j))).coeff 5≠0 ∧
      IsCoprime ((openingPoly 0).map (residueAt (roots j))) ((normPoly (X:ZPoly)).map (residueAt (roots j))) := by
  fin_cases j
  · exact f253_section

theorem factor0_excluded {K : Type*} [Field K] [CharZero K] (g u : K)
    (r : diagonalRoot 0 g=0) (D0 : carrier g u=0) (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) :
    Legendre.FullFourth.norm g u u≠0 :=
  source_factor_excluded 0 roots 4 (by decide) leading split 5
    ((openingPoly_degree 0).trans (by decide)) (by decide) section_complete g u r D0 u0 u1 u2

end Factor0

namespace Factor1

private def roots : Fin 1→ℤ := ![281]

private theorem leading : residueMap (diagonalPoly 1).leadingCoeff≠0 := by
  have h := diagonal_leading 1 1 (by decide) (by decide)
  rw [h]
  decide

private theorem split : (diagonalPoly 1).map residueMap=C (6:ResidueField)*∏j,(X-C (roots j:ResidueField)) := by
  have h := modular_split 1 roots 6 (by decide)
  simpa only [Int.cast_ofNat] using h

private theorem section_complete (j : Fin 1) :
    ((openingPoly 1).map (residueAt (roots j))).coeff 3≠0 ∧
      IsCoprime ((openingPoly 1).map (residueAt (roots j))) ((normPoly (X:ZPoly)).map (residueAt (roots j))) := by
  fin_cases j
  · exact f281_section

theorem factor1_excluded {K : Type*} [Field K] [CharZero K] (g u : K)
    (r : diagonalRoot 1 g=0) (D0 : carrier g u=0) (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) :
    Legendre.FullFourth.norm g u u≠0 :=
  source_factor_excluded 1 roots 6 (by decide) leading split 3
    ((openingPoly_degree 1).trans (by decide)) (by decide) section_complete g u r D0 u0 u1 u2

end Factor1

namespace Factor2

private def roots : Fin 1→ℤ := ![309]

private theorem leading : residueMap (diagonalPoly 2).leadingCoeff≠0 := by
  have h := diagonal_leading 2 1 (by decide) (by decide)
  rw [h]
  decide

private theorem split : (diagonalPoly 2).map residueMap=C (12:ResidueField)*∏j,(X-C (roots j:ResidueField)) := by
  have h := modular_split 2 roots 12 (by decide)
  simpa only [Int.cast_ofNat] using h

private theorem section_complete (j : Fin 1) :
    ((openingPoly 2).map (residueAt (roots j))).coeff 5≠0 ∧
      IsCoprime ((openingPoly 2).map (residueAt (roots j))) ((normPoly (X:ZPoly)).map (residueAt (roots j))) := by
  fin_cases j
  · exact f309_section

theorem factor2_excluded {K : Type*} [Field K] [CharZero K] (g u : K)
    (r : diagonalRoot 2 g=0) (D0 : carrier g u=0) (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) :
    Legendre.FullFourth.norm g u u≠0 :=
  source_factor_excluded 2 roots 12 (by decide) leading split 5
    ((openingPoly_degree 2).trans (by decide)) (by decide) section_complete g u r D0 u0 u1 u2

end Factor2

namespace Factor3

private def roots : Fin 3→ℤ := ![152,247,275]

private theorem leading : residueMap (diagonalPoly 3).leadingCoeff≠0 := by
  have h := diagonal_leading 3 3 (by decide) (by decide)
  rw [h]
  decide

private theorem split : (diagonalPoly 3).map residueMap=C (210:ResidueField)*∏j,(X-C (roots j:ResidueField)) := by
  have h := modular_split 3 roots 210 (by decide)
  simpa only [Int.cast_ofNat] using h

private theorem section_complete (j : Fin 3) :
    ((openingPoly 3).map (residueAt (roots j))).coeff 5≠0 ∧
      IsCoprime ((openingPoly 3).map (residueAt (roots j))) ((normPoly (X:ZPoly)).map (residueAt (roots j))) := by
  fin_cases j
  · exact f152_section
  · exact f247_section
  · exact f275_section

theorem factor3_excluded {K : Type*} [Field K] [CharZero K] (g u : K)
    (r : diagonalRoot 3 g=0) (D0 : carrier g u=0) (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) :
    Legendre.FullFourth.norm g u u≠0 :=
  source_factor_excluded 3 roots 210 (by decide) leading split 5
    ((openingPoly_degree 3).trans (by decide)) (by decide) section_complete g u r D0 u0 u1 u2

end Factor3

namespace Factor4

private def roots : Fin 2→ℤ := ![7,331]

private theorem leading : residueMap (diagonalPoly 4).leadingCoeff≠0 := by
  have h := diagonal_leading 4 2 (by decide) (by decide)
  rw [h]
  decide

private theorem split : (diagonalPoly 4).map residueMap=C (8:ResidueField)*∏j,(X-C (roots j:ResidueField)) := by
  have h := modular_split 4 roots 8 (by decide)
  simpa only [Int.cast_ofNat] using h

private theorem section_complete (j : Fin 2) :
    ((openingPoly 4).map (residueAt (roots j))).coeff 5≠0 ∧
      IsCoprime ((openingPoly 4).map (residueAt (roots j))) ((normPoly (X:ZPoly)).map (residueAt (roots j))) := by
  fin_cases j
  · exact f7_section
  · exact f331_section

theorem factor4_excluded {K : Type*} [Field K] [CharZero K] (g u : K)
    (r : diagonalRoot 4 g=0) (D0 : carrier g u=0) (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) :
    Legendre.FullFourth.norm g u u≠0 :=
  source_factor_excluded 4 roots 8 (by decide) leading split 5
    ((openingPoly_degree 4).trans (by decide)) (by decide) section_complete g u r D0 u0 u1 u2

end Factor4

namespace Factor5

private def roots : Fin 2→ℤ := ![4,165]

private theorem leading : residueMap (diagonalPoly 5).leadingCoeff≠0 := by
  have h := diagonal_leading 5 2 (by decide) (by decide)
  rw [h]
  decide

private theorem split : (diagonalPoly 5).map residueMap=C (24:ResidueField)*∏j,(X-C (roots j:ResidueField)) := by
  have h := modular_split 5 roots 24 (by decide)
  simpa only [Int.cast_ofNat] using h

private theorem section_complete (j : Fin 2) :
    ((openingPoly 5).map (residueAt (roots j))).coeff 5≠0 ∧
      IsCoprime ((openingPoly 5).map (residueAt (roots j))) ((normPoly (X:ZPoly)).map (residueAt (roots j))) := by
  fin_cases j
  · exact f4_section
  · exact f165_section

theorem factor5_excluded {K : Type*} [Field K] [CharZero K] (g u : K)
    (r : diagonalRoot 5 g=0) (D0 : carrier g u=0) (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) :
    Legendre.FullFourth.norm g u u≠0 :=
  source_factor_excluded 5 roots 24 (by decide) leading split 5
    ((openingPoly_degree 5).trans (by decide)) (by decide) section_complete g u r D0 u0 u1 u2

end Factor5

/-- The six diagonal factors are hypotheses from a separate chart classification.
The primitive equal-opening carrier is also an explicit hypothesis. -/
theorem split_candidate_excluded {K : Type*} [Field K] [CharZero K] (g u : K)
    (h : ∃i,diagonalRoot i g=0) (D0 : carrier g u=0) (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) :
    Legendre.FullFourth.norm g u u≠0 := by
  obtain ⟨i,hr⟩ := h
  fin_cases i
  · exact Factor0.factor0_excluded g u hr D0 u0 u1 u2
  · exact Factor1.factor1_excluded g u hr D0 u0 u1 u2
  · exact Factor2.factor2_excluded g u hr D0 u0 u1 u2
  · exact Factor3.factor3_excluded g u hr D0 u0 u1 u2
  · exact Factor4.factor4_excluded g u hr D0 u0 u1 u2
  · exact Factor5.factor5_excluded g u hr D0 u0 u1 u2

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
