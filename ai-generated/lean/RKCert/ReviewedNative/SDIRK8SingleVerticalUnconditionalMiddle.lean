module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOnePhysicalMassResultant
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoPhysicalMassResultant
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalSpectrum
public import RKCert.ReviewedNative.SDIRK8OrderedMiddleClocks
import Mathlib.Tactic.Ring

@[expose] public section

/-! The ordinary mass determinant cannot vanish on either singly vertical locus.
The two central physical clocks follow from the original calibrated cofactor identities. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def OrderedMass (F : Frame A b g) (e r : Bool→Leg K) : Prop :=
  let a := table g F.t F.u e r
  let t := a [.hop g]
  detTwo (a []) ≠ 0 ∧ t false false ≠ 0 ∧ colCross t (a []) ≠ 0 ∧ rowCross t (a []) ≠ 0 ∧
    nodes A (F.spine.node 4) = rowCross t (a [.mark 0])/rowCross t (a []) ∧
    nodes A (F.spine.node 5) = colCross t (a [.mark 0])/colCross t (a [])

theorem Calibrated.with_mass {F : Frame A b g} {e r : Bool→Leg K} (cal : Calibrated F e r)
    (mass : detTwo (table g F.t F.u e r []) ≠ 0) : OrderedMass F e r := by
  obtain ⟨c,l⟩ := nonzero_crosses cal.2.1 cal.2.2 mass
  exact ⟨mass,cal.2.2,c,l,cal.read_clocks mass⟩

private theorem det_transpose (m : Two K) : detTwo (fun i j=>m j i)=detTwo m := by
  unfold detTwo; ring

private theorem front_coordinates (F : Frame A b g) (d : CellData) (v : K)
    (cal : Calibrated F (frontVertical g F.t) (regular g (nodes A (F.spine.node 6))))
    (tab : ∀ z,litCell true g F.t F.u z = modelTable d g v z)
    (paid : ∀ a,modelDet d .hop g v a=0 → modelDet d .mass g v a ≠ 0) :
    OrderedMass F (frontVertical g F.t) (regular g (nodes A (F.spine.node 6))) := by
  let clock := nodes A (F.spine.node 6)
  have cc : 1-(1-clock)=clock := by ring
  have obs : gateAt .strict true g F.t F.u clock=0 := cal.2.1.strict
  have z := unscaled_mass_live d true g F.t F.u v (1-clock) tab
    (show gateAt .strict true g F.t F.u (1-(1-clock))=0 by rw [cc,obs]) (paid _)
  apply Calibrated.with_mass cal
  change detTwo (table g F.t F.u (frontVertical g F.t) (regular g (1-(1-clock))) []) ≠ 0 at z
  rw [cc] at z
  exact z

private theorem rear_coordinates (F : Frame A b g) (d : CellData) (v : K)
    (cal : Calibrated F (regular g (nodes A (F.spine.node 3))) (rearVertical g F.u))
    (tab : ∀ z,litCell false g F.t F.u z = modelTable d g v z)
    (paid : ∀ a,modelDet d .hop g v a=0 → modelDet d .mass g v a ≠ 0) :
    OrderedMass F (regular g (nodes A (F.spine.node 3))) (rearVertical g F.u) := by
  let clock := nodes A (F.spine.node 3)
  have obs : gateAt .strict false g F.t F.u clock=0 := (det_transpose _).trans cal.2.1.strict
  have z := unscaled_mass_live d false g F.t F.u v clock tab obs (paid clock)
  apply Calibrated.with_mass cal
  change detTwo (fun i j=>table g F.t F.u (regular g clock) (rearVertical g F.u) [] j i) ≠ 0 at z
  rwa [det_transpose] at z

variable [CharZero K]

theorem actual_single_vertical_middle (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (walk : ∃ j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      ((F.t=g ∨ F.t=2*g) → OrderedMass F (frontVertical g F.t) (regular g (nodes A (F.spine.node 6)))) ∧
      ((F.u=g ∨ F.u=2*g) → OrderedMass F (regular g (nodes A (F.spine.node 3))) (rearVertical g F.u)) := by
  obtain ⟨F,h,fc,rc⟩ := original_ordered_middle_clocks o w lo ng hd walk
  obtain ⟨J,_,a,b,c,d⟩ := actual_single_vertical_spectrum o w lo ng hd walk
  have same (i : Fin 10) : J.spine.node i=F.spine.node i := Fin.ext ((J.index i).trans (F.index i).symm)
  have jt : J.t=F.t := by unfold Frame.t; rw [same]
  have ju : J.u=F.u := by unfold Frame.u; rw [same]
  rw [jt,ju] at a b c d
  refine ⟨F,h,?_,?_⟩
  · rintro (q|q)
    · apply front_coordinates F dataOne (F.u/g) (fc (Or.inl q))
      · intro z; simpa only [q,div_mul_cancel₀ _ ng] using tableOneFront g (F.u/g) z
      · exact fun z => MassOne.model_mass_nonzero g _ z (a q).1 (a q).2
    · apply front_coordinates F dataTwo (F.u/g) (fc (Or.inr q))
      · intro z; simpa only [q,div_mul_cancel₀ _ ng] using tableTwoFront g (F.u/g) z
      · exact fun z => MassTwo.model_mass_nonzero g _ z (c q).1 (c q).2
  · rintro (q|q)
    · apply rear_coordinates F dataOne (F.t/g) (rc (Or.inl q))
      · intro z; simpa only [q,div_mul_cancel₀ _ ng] using tableOneRear g (F.t/g) z
      · exact fun z => MassOne.model_mass_nonzero g _ z (b q).1 (b q).2
    · apply rear_coordinates F dataTwo (F.t/g) (rc (Or.inr q))
      · intro z; simpa only [q,div_mul_cancel₀ _ ng] using tableTwoRear g (F.t/g) z
      · exact fun z => MassTwo.model_mass_nonzero g _ z (d q).1 (d q).2

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
