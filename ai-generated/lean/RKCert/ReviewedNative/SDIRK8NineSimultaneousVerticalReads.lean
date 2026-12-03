module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The adapted physical pencil in the doubly vertical case. Its mass
and strict-hop entries already suffice for the scalar obstruction; the
clock entries are also paid. -/
namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes
open GradedPathHeight GradedPathHeight.Words GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes
open FrontRead RearRead DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def adaptedGates (g t u : K) : Prop := Gates (cells g t u []) (cells g t u [.mark 0]) (cells g t u [.hop g])

theorem original_adapted_gates (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends)
    (third : nodes A (F.spine.node 3)=g ∨ nodes A (F.spine.node 3)=g+F.t)
    (third' : nodes A (F.spine.node 6)=1-g ∨ nodes A (F.spine.node 6)=1-g-F.u) : adaptedGates g F.t F.u := by
  let r:=output A b g F.u
  let e:=input A g F.t
  let N:=edgeMatrix A g
  obtain ⟨f,last⟩:=phase_cuts F o lo ng hd h third third'
  have ec (j : Bool) : F.cover.Col 4 (e j):=by
    cases j with
    | false=>
      change F.cover.Col 4 (act A (.hop g) F.frontHead)
      rw [act_hop]
      exact F.cover.col_power h.front 1
    | true=>exact f
  have rc (i : Bool) : F.cover.Row 5 (r i):=by
    cases i with
    | false=>
      change F.cover.Row 5 (F.rearHead ᵥ* edgeMatrix A g)
      simpa only [pow_one] using F.cover.row_power (c:=5) (n:=1) h.rear
    | true=>exact last
  have m : massRead r e=cells g F.t F.u [] :=by
    funext i j
    exact original_cells o g F.t F.u [] (by change 0≤1; decide) i j
  have k : clockRead (nodes A) r e=cells g F.t F.u [.mark 0] :=by
    funext i j
    have m0:=original_cells o g F.t F.u [.mark 0] (by change 1≤1; decide) i j
    change r i ⬝ᵥ act A (.mark 0) (e j)=_ at m0
    rw [act_mark] at m0
    have eq : Words.diag (nodes A) 0 (e j)=(fun q=>nodes A q*e j q):=by
      funext q
      exact congrArg (fun z=>z*e j q) (sub_zero _)
    rw [eq] at m0
    exact m0
  have n : hopRead N r e=cells g F.t F.u [.hop g] :=by
    funext i j
    have m0:=original_cells o g F.t F.u [.hop g] (by change 1≤1; decide) i j
    change r i ⬝ᵥ act A (.hop g) (e j)=_ at m0
    rw [act_hop,fw,pow_one] at m0
    exact m0
  unfold adaptedGates
  rw [←m,←k,←n]
  exact on_two_levels F.cover (F.alone 4) (F.alone 5) (nodes A) r e rc ec

theorem physical_double_vertical_gates (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      ((F.t=g ∨ F.t=2*g) → (F.u=g ∨ F.u=2*g) → adaptedGates g F.t F.u) := by
  obtain ⟨F,h,f1,f2,r1,r2⟩:=Frame.physical_fourth_verticals o w lo ng hd walk
  refine ⟨F,h,?_⟩
  intro front rear
  apply original_adapted_gates F o lo ng hd h
  · rcases front with v|v
    · exact Or.inr (by rw [v];linear_combination f1 v)
    · exact Or.inl (f2 v)
  · rcases rear with v|v
    · exact Or.inr (by rw [v];linear_combination -(r1 v))
    · exact Or.inl (by linear_combination -(r2 v))

end RKResearch.Certified.Graded.DepthNine.VerticalNodes
