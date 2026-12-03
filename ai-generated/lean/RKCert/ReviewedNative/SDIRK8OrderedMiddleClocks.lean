module

public import RKCert.ReviewedNative.SDIRK8HybridCoordinates
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Original one-sided nine-edge pencil, with ordered middle clocks and a
strict entry nonzero unconditionally. Inverting the mass determinant, when
justified, now recovers both clocks without separate divisor hypotheses. -/

namespace RKResearch.Certified.Graded.DepthNine.Hybrid

open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words GradedPathHeight.MiddlePencil
open ShiftedWords ShiftedProbes RearRead VerticalNodes DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

def Calibrated (F : Frame A b g) (e r : Bool→Leg K) : Prop :=
  let a := table g F.t F.u e r
  ClockCoordinates (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5))
      (a []) (a [.mark 0]) (a [.hop g]) ∧
    Gates (a []) (a [.mark 0]) (a [.hop g]) ∧ a [.hop g] false false ≠ 0

theorem Calibrated.read_clocks {F : Frame A b g} {e r : Bool→Leg K} (p : Calibrated F e r)
    (live : detTwo (table g F.t F.u e r []) ≠ 0) :
    let a := table g F.t F.u e r
    let t := a [.hop g]
    nodes A (F.spine.node 4) = rowCross t (a [.mark 0]) / rowCross t (a []) ∧
      nodes A (F.spine.node 5) = colCross t (a [.mark 0]) / colCross t (a []) :=
  ordered_fractions p.1 p.2.1 p.2.2 live

private theorem regular_input_support (F : Frame A b g) (h : F.Ends) (j : Bool) :
    F.cover.Col 4 (col A g F.t (regular g (nodes A (F.spine.node 3)) j)) := by
  cases j with
  | false=>
    change F.cover.Col 4 (act A (.hop g) F.frontHead)
    rw [act_hop]
    exact F.cover.col_power h.front 1
  | true=>
    change F.cover.Col 4 (act A (.mark (nodes A (F.spine.node 3))) F.frontHead)
    apply next_col (k:=3) h.front
    intro i live level
    exact congrArg (nodes A) ((F.alone 3).2.2 i live level)

private theorem regular_output_support (F : Frame A b g) (h : F.Ends) (i : Bool) :
    F.cover.Row 5 (rowLeg A b g F.u (regular g (nodes A (F.spine.node 6)) i)) := by
  cases i with
  | false=>
    change F.cover.Row 5 (adjAct A (.hop g) F.rearHead)
    rw [adj_hop,←row_one_is_step]
    exact F.cover.row_power (c:=5) (n:=1) h.rear
  | true=>
    let d:=nodes A (F.spine.node 6)
    change F.cover.Row 5 (adjAct A (.mark d) F.rearHead)
    have eq : adjAct A (.mark d) F.rearHead=codiag (nodes A) d F.rearHead:=by
      funext k
      change nodes A k*F.rearHead k-d*F.rearHead k=F.rearHead k*(nodes A k-d)
      ring
    rw [eq]
    apply F.cover.mark_row (a:=5) h.rear
    intro k live level
    exact sub_eq_zero.mpr (congrArg (nodes A) ((F.alone 6).2.2 k live level))

variable [CharZero K]

theorem original_ordered_middle_clocks (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      ((F.t=g ∨ F.t=2*g) → Calibrated F (frontVertical g F.t) (regular g (nodes A (F.spine.node 6)))) ∧
      ((F.u=g ∨ F.u=2*g) → Calibrated F (regular g (nodes A (F.spine.node 3))) (rearVertical g F.u)) := by
  obtain ⟨F,h,f1,f2,r1,r2⟩:=Frame.physical_fourth_verticals o w lo ng hd walk
  obtain ⟨J,_,_,_,couple⟩:=Frame.original_full_chain_heads_live o w lo ng hd walk
  have same (i : Fin 10) : J.spine.node i=F.spine.node i:=Fin.ext ((J.index i).trans (F.index i).symm)
  have et : J.t=F.t := by unfold Frame.t; rw [same]
  have eu : J.u=F.u := by unfold Frame.u; rw [same]
  rw [et,eu] at couple
  refine ⟨F,h,?_,?_⟩
  · intro v
    have third : nodes A (F.spine.node 3)=g ∨ nodes A (F.spine.node 3)=g+F.t := by
      rcases v with v|v
      · exact Or.inr (by rw [v];linear_combination f1 v)
      · exact Or.inl (f2 v)
    have ec (j : Bool) : F.cover.Col 4 (col A g F.t (frontVertical g F.t j)) := by
      cases j with
      | false=>
        change F.cover.Col 4 (act A (.hop g) F.frontHead)
        rw [act_hop]
        exact F.cover.col_power h.front 1
      | true=>exact front_cubic_cut F o lo ng hd h third
    have rc:=regular_output_support F h
    exact ⟨supported_coordinates F o _ _ (fun j=>by cases j <;> exact (by decide : 3≤3))
             (fun j=>by cases j <;> exact (by decide : 3≤3)) ec rc,
           front_special_pencil F o lo ng hd h third,couple⟩
  · intro v
    have third : nodes A (F.spine.node 6)=1-g ∨ nodes A (F.spine.node 6)=1-g-F.u := by
      rcases v with v|v
      · exact Or.inr (by rw [v];linear_combination -(r1 v))
      · exact Or.inl (by linear_combination -(r2 v))
    have rc (j : Bool) : F.cover.Row 5 (rowLeg A b g F.u (rearVertical g F.u j)) := by
      cases j with
      | false=>
        change F.cover.Row 5 (adjAct A (.hop g) F.rearHead)
        rw [adj_hop,←row_one_is_step]
        exact F.cover.row_power (c:=5) (n:=1) h.rear
      | true=>exact rear_cubic_cut F o lo ng hd h third
    have ec:=regular_input_support F h
    exact ⟨supported_coordinates F o _ _ (fun j=>by cases j <;> exact (by decide : 3≤3))
             (fun j=>by cases j <;> exact (by decide : 3≤3)) ec rc,
           rear_special_pencil F o lo ng hd h third,couple⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid
