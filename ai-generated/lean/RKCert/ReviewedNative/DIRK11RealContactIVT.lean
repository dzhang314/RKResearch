module

public import RKCert.ReviewedNative.DIRK11RealContactSweep
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Direct real IVT for the calibrated cubic contact. This adapter
only leaves the continuity and endpoint-box membership of the
selected a,p,r functions as inputs, not the contact step itself. -/
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact

open Set

noncomputable def zLeft : ℝ := (End0.b0.lo:ℝ)/(scale:ℝ)
noncomputable def zRight : ℝ := (End1.b0.lo:ℝ)/(scale:ℝ)

theorem z_bounds : zLeft<zRight := by norm_num [zLeft,zRight,End0.b0,End1.b0,scale]

private theorem widen {narrow wide : Box} {x : ℝ}
    (l : wide.lo≤narrow.lo) (u : narrow.hi≤wide.hi)
    (h : narrow.covers x) : wide.covers x :=
  ⟨(by exact_mod_cast l : (wide.lo:ℝ)≤(narrow.lo:ℝ)).trans h.1,
    h.2.trans (by exact_mod_cast u)⟩

theorem end0_subset {x : Inputs} (h : End0.Domain x) : Sweep.Domain x :=
  ⟨widen (by decide +kernel) (by decide +kernel) h.z,
   widen (by decide +kernel) (by decide +kernel) h.a,
   widen (by decide +kernel) (by decide +kernel) h.p,
   widen (by decide +kernel) (by decide +kernel) h.r⟩

theorem end1_subset {x : Inputs} (h : End1.Domain x) : Sweep.Domain x :=
  ⟨widen (by decide +kernel) (by decide +kernel) h.z,
   widen (by decide +kernel) (by decide +kernel) h.a,
   widen (by decide +kernel) (by decide +kernel) h.p,
   widen (by decide +kernel) (by decide +kernel) h.r⟩

noncomputable def through (a p r : ℝ→ℝ) (z : ℝ) : Inputs := ⟨z,a z,p z,r z⟩

/-- The last scalar contact and all three calibrated ghost roots.
Apply this to the consecutively selected a,p,r roots after checking
the three individual brackets and the refined endpoint memberships. -/
theorem exists_contact_of_selection (a p r : ℝ→ℝ)
    (ha : ContinuousOn a (Icc zLeft zRight))
    (hp : ContinuousOn p (Icc zLeft zRight))
    (hr : ContinuousOn r (Icc zLeft zRight))
    (dom : ∀ z∈Icc zLeft zRight, Sweep.Domain (through a p r z))
    (l : End0.Domain (through a p r zLeft))
    (u : End1.Domain (through a p r zRight)) :
    ∃ z∈Ioo zLeft zRight,
      value (through a p r z)=0 ∧
      (Gamma (through a p r z)).eval (r z)=0 ∧
      (Gamma (through a p r z)).eval (secondRootClock (through a p r z))=0 ∧
      (Gamma (through a p r z)).eval (thirdRootClock (through a p r z))=0 := by
  let g : ℝ→ℝ := fun z => value (through a p r z)
  have cont : ContinuousOn g (Icc zLeft zRight) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Sweep.contact_continuous (f:=fun z : Icc zLeft zRight => through a p r z)
      continuous_subtype_val
      (continuousOn_iff_continuous_domRestrict.mp ha)
      (continuousOn_iff_continuous_domRestrict.mp hp)
      (continuousOn_iff_continuous_domRestrict.mp hr)
      (fun z => dom z z.property)
  have hl : g zLeft<0 := left l
  have hu : 0<g zRight := right u
  obtain ⟨z,hz,hval⟩ := intermediate_value_Icc z_bounds.le cont ⟨hl.le,hu.le⟩
  have inner : z∈Ioo zLeft zRight := by
    refine ⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩
    · intro e; rw [←e] at hval; exact hl.ne hval
    · intro e; rw [e] at hval; exact hu.ne' hval
  exact ⟨z,inner,hval,Sweep.gamma_roots (dom z hz) hval⟩

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.exists_contact_of_selection
