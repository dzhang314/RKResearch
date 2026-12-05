module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveOppositeTensorDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionLead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSqrt2Section
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveG1I3Match
public import RKCert.ReviewedNative.GradedPaddedProjection
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! A nonzero diagonal eliminant over Z[sqrt(2)]. Only the
clock equation's degree is required to survive the finite
specialization. This does not yet assert a zero of the
eliminant for an original tableau. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
open Polynomial

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

private theorem modular_S_degree : (symbolicS.map atOne).natDegree=18 := by
  rw [sqrt2_g1_section.1]
  exact G1Receipt.actual_S_g1_degree_leading.1

theorem symbolic_S_degree : symbolicS.natDegree=18 := by
  have upper : symbolicS.natDegree≤18 :=
    archive_opposite_S_natDegree_le (X:Base[X]) (C firstOpening)
  refine le_antisymm upper ?_
  rw [←modular_S_degree]
  exact natDegree_map_le

noncomputable def diagonalEliminant : Base[X] :=
  symbolicS.resultant symbolicI3 18 symbolicI3.natDegree

theorem sqrt2_mod_padded_resultant_ne_zero :
    (symbolicS.map atOne).resultant (symbolicI3.map atOne) 18 symbolicI3.natDegree≠0 := by
  have live : symbolicS.map atOne≠0 := by
    intro hz
    have h:=modular_S_degree
    rw [hz,natDegree_zero] at h
    exact (show (0:ℕ)≠18 by decide) h
  have cop : IsCoprime (symbolicS.map atOne) (symbolicI3.map atOne) := by
    rw [sqrt2_g1_section.1,sqrt2_g1_section.2]
    exact G1Samples.archive_opposite_g1_coprime_1031
  obtain ⟨u,v,huv⟩ := cop
  have bez : symbolicS.map atOne*u+symbolicI3.map atOne*v=C (1:ZMod 1031) := by
    rw [mul_comm (symbolicS.map atOne) u,mul_comm (symbolicI3.map atOne) v,C_1]
    exact huv
  exact PaddedProjection.section_unit (r:=1) live modular_S_degree
    natDegree_map_le one_ne_zero u v bez

theorem symbolic_diagonal_eliminant_ne_zero : diagonalEliminant≠0 := by
  intro hz
  have hmap : atOne (symbolicS.resultant symbolicI3 18 symbolicI3.natDegree)=0 := by
    simpa only [diagonalEliminant,map_zero] using congrArg atOne hz
  exact sqrt2_mod_padded_resultant_ne_zero (by rw [resultant_map_map,hmap])

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Sqrt2Section
