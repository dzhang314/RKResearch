module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalCutSupport
public import RKCert.ReviewedNative.SDIRK8HybridTwoSiteGates
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The singular end uses the rooted cubic and the hopped head, while the
opposite end uses its actual fourth clock, even if its penultimate output
weight vanishes. The second result is on the original signed row; no
reversed tableau is assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words GradedPathHeight.MiddlePencil
open ShiftedWords ShiftedProbes RearRead VerticalNodes
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def regular (g c : K) : Bool→Leg K
  | false=>.head [.hop g]
  | true=>.head [.mark c]

def frontVertical (g t : K) : Bool→Leg K
  | false=>.head [.hop g]
  | true=>.seed (frontList g t)

def rearVertical (g u : K) : Bool→Leg K
  | false=>.head [.hop g]
  | true=>.seed (rearList g u)

def pencil (g t u : K) (e r : Bool→Leg K) : Prop :=
  Gates (table g t u e r []) (table g t u e r [.mark 0]) (table g t u e r [.hop g])

private theorem regular_col (F : Frame A b g) (h : F.Ends) (j : Bool) :
    F.cover.Col 4 (col A g F.t (regular g (nodes A (F.spine.node 3)) j)) := by
  cases j with
  | false=>
    change F.cover.Col 4 (act A (.hop g) F.frontHead)
    rw [act_hop]
    exact F.cover.col_power h.front 1
  | true=>
    change F.cover.Col 4 (act A (.mark (nodes A (F.spine.node 3))) F.frontHead)
    apply next_col (k:=3) h.front
    intro i alive level
    exact congrArg (nodes A) ((F.alone 3).2.2 i alive level)

private theorem regular_row (F : Frame A b g) (h : F.Ends) (i : Bool) :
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
    intro k alive level
    exact sub_eq_zero.mpr (congrArg (nodes A) ((F.alone 6).2.2 k alive level))

variable [CharZero K]

theorem front_special_pencil (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends)
    (third : nodes A (F.spine.node 3)=g ∨ nodes A (F.spine.node 3)=g+F.t) :
    pencil g F.t F.u (frontVertical g F.t) (regular g (nodes A (F.spine.node 6))) := by
  apply supported_gates F o _ _ (fun j=>by cases j <;> exact (by decide : 3≤3)) (fun i=>by cases i <;> exact (by decide : 3≤3))
  · intro j
    cases j with
    | false=>exact regular_col F h false
    | true=>exact front_cubic_cut F o lo ng hd h third
  · exact regular_row F h

theorem rear_special_pencil (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends)
    (third : nodes A (F.spine.node 6)=1-g ∨ nodes A (F.spine.node 6)=1-g-F.u) :
    pencil g F.t F.u (regular g (nodes A (F.spine.node 3))) (rearVertical g F.u) := by
  apply supported_gates F o _ _ (fun j=>by cases j <;> exact (by decide : 3≤3)) (fun i=>by cases i <;> exact (by decide : 3≤3))
  · exact regular_col F h
  · intro i
    cases i with
    | false=>exact regular_row F h false
    | true=>exact rear_cubic_cut F o lo ng hd h third

theorem original_one_sided_pencils (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      ((F.t=g ∨ F.t=2*g) → pencil g F.t F.u (frontVertical g F.t) (regular g (nodes A (F.spine.node 6)))) ∧
      ((F.u=g ∨ F.u=2*g) → pencil g F.t F.u (regular g (nodes A (F.spine.node 3))) (rearVertical g F.u)) := by
  obtain ⟨F,h,f1,f2,r1,r2⟩:=Frame.physical_fourth_verticals o w lo ng hd walk
  refine ⟨F,h,?_,?_⟩
  · rintro (v|v)
    · exact front_special_pencil F o lo ng hd h (Or.inr (by rw [v];linear_combination f1 v))
    · exact front_special_pencil F o lo ng hd h (Or.inl (f2 v))
  · rintro (v|v)
    · exact rear_special_pencil F o lo ng hd h (Or.inr (by rw [v];linear_combination -(r1 v)))
    · exact rear_special_pencil F o lo ng hd h (Or.inl (by linear_combination -(r2 v)))

end RKResearch.Certified.Graded.DepthNine.Hybrid
