module

public import RKCert.ReviewedNative.GradedTwoClockMiddlePencil
public import RKCert.ReviewedNative.SDIRK8NineOriginalHeadsLive

@[expose] public section

/-! Three original bilinear gates at the fourth clock from each end. The
right-hand clock is in ordinary coordinates. Replacing its centered mark
by the local reverse mark negates the second row of all three matrices. -/
namespace RKResearch.Certified.Graded.DepthNine.MiddleWords
open ShiftedWords DepthEight.Accelerated GradedPathHeight.MiddlePencil
variable {K : Type*} [Field K]

def letter (g c : K) : Bool→Letter K
  | false=>.hop g
  | true=>.mark c

def bare (g t u a d : K) : Two K:=fun i j=>trace g t u [letter g a j,letter g d i]
def clock (g t u a d : K) : Two K:=fun i j=>trace g t u [letter g a j,.mark 0,letter g d i]
def strict (g t u a d : K) : Two K:=fun i j=>trace g t u [letter g a j,.hop g,letter g d i]

end RKResearch.Certified.Graded.DepthNine.MiddleWords

namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words GradedPathHeight.MiddlePencil
open ShiftedWords ShiftedProbes DepthEight.Accelerated MiddleWords
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_middle_gates (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    Gates (bare g F.t F.u (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6)))
      (clock g F.t F.u (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6)))
      (strict g F.t F.u (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6))) := by
  let N:=edgeMatrix A g
  let a:=nodes A (F.spine.node 3)
  let d:=nodes A (F.spine.node 6)
  let e (j : Bool):=act A (letter g a j) F.frontHead
  let r : Bool→Fin s→K:=fun i=>if i then codiag (nodes A) d F.rearHead else F.rearHead ᵥ* N
  have ec (j : Bool) : F.cover.Col 4 (e j):=by
    apply next_col (k:=3) h.front
    cases j with
    | false=>rfl
    | true=>intro i alive level;exact congrArg (nodes A) ((F.alone 3).2.2 i alive level)
  have rc (i : Bool) : F.cover.Row 5 (r i):=by
    cases i with
    | false=>simpa only [r,N,Bool.false_eq_true,ite_false,pow_one] using F.cover.row_power (c:=5) (n:=1) h.rear
    | true=>
      apply F.cover.mark_row (a:=5) h.rear
      intro i alive level
      exact sub_eq_zero.mpr (congrArg (nodes A) ((F.alone 6).2.2 i alive level))
  have last (i : Bool) (v : Fin s→K) : F.rearHead ⬝ᵥ act A (letter g d i) v=r i ⬝ᵥ v:=by
    cases i with
    | false=>simp only [letter,act_hop,fw,pow_one,r,Bool.false_eq_true,ite_false,N,Matrix.dotProduct_mulVec]
    | true=>exact (congrArg (fun x=>F.rearHead ⬝ᵥ x) (act_mark A d v)).trans (move_diag _ _ _ _)
  have m : bare g F.t F.u a d=massRead r e:=by
    funext i j
    unfold bare
    rw [←trace_true o _ _ _ _ (by change 2≤3;decide)]
    exact last i (e j)
  have cm : clock g F.t F.u a d=clockRead (nodes A) r e:=by
    funext i j
    unfold clock
    rw [←trace_true o _ _ _ _ (by change 3≤3;decide)]
    change F.rearHead ⬝ᵥ act A (letter g d i) (act A (.mark 0) (e j))=_
    rw [last,act_mark]
    have eq : Words.diag (nodes A) 0 (e j)=(fun q=>nodes A q*e j q):=by
      funext q
      exact congrArg (fun z=>z*e j q) (sub_zero _)
    exact congrArg (fun v=>r i ⬝ᵥ v) eq
  have sm : strict g F.t F.u a d=hopRead N r e:=by
    funext i j
    unfold strict
    rw [←trace_true o _ _ _ _ (by change 3≤3;decide)]
    change F.rearHead ⬝ᵥ act A (letter g d i) (act A (.hop g) (e j))=_
    rw [last,act_hop]
    simp only [fw,pow_one,hopRead,N]
  change Gates (bare g F.t F.u a d) (clock g F.t F.u a d) (strict g F.t F.u a d)
  rw [m,cm,sm]
  exact on_two_levels F.cover (F.alone 4) (F.alone 5) (nodes A) r e rc ec

theorem physical_middle_pencil (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      Gates (bare g F.t F.u (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6)))
        (clock g F.t F.u (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6)))
        (strict g F.t F.u (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6))) ∧
      strict g F.t F.u (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6)) false false≠0 := by
  obtain ⟨F,h,_,_,live⟩:=original_full_chain_heads_live o w lo ng hd walk
  exact ⟨F,h,F.original_middle_gates o h,live⟩

end RKResearch.Certified.Graded.DepthNine.Frame
