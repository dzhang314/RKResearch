module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalErase

@[expose] public section

/-! All pairwise fourth-clock eliminants vanish on an original singly
vertical chain. No leading coefficient or individual weight is inverted. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid
open GradedPathHeight GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes
variable {K : Type*} [Field K]

inductive GateId where | strict | mass | clock

def gateAt (i : GateId) (front : Bool) (g t u c : K) :=
  let v:=orientedTable front g t u c
  match i with
  | .strict=>detTwo (v [.hop g])
  | .mass=>polar (v []) (v [.hop g])
  | .clock=>polar (v [.mark 0]) (v [.hop g])

theorem gate_affine (i : GateId) (front : Bool) (g t u c : K) :
    gateAt i front g t u c=gateAt i front g t u 0+c*(gateAt i front g t u 1-gateAt i front g t u 0) := by
  cases i <;> simp only [gateAt,detTwo,polar,oriented_const front g t u c,oriented_const front g t u 1,
    oriented_affine front g t u c,oriented_affine front g t u 1] <;> ring

def eliminant (i j : GateId) (front : Bool) (g t u : K) :=
  (gateAt i front g t u 1-gateAt i front g t u 0)*gateAt j front g t u 0-
  (gateAt j front g t u 1-gateAt j front g t u 0)*gateAt i front g t u 0

theorem common_point {front : Bool} {g t u c : K} (h : ∀i,gateAt i front g t u c=0) (i j : GateId) :
    eliminant i j front g t u=0 := by
  have f:=(h i).symm.trans (gate_affine i front g t u c)
  have k:=(h j).symm.trans (gate_affine j front g t u c)
  unfold eliminant
  linear_combination (gateAt j front g t u 1-gateAt j front g t u 0)*f -
    (gateAt i front g t u 1-gateAt i front g t u 0)*k

private theorem detTranspose (a : Two K) : detTwo (fun i j=>a j i)=detTwo a := by unfold detTwo;ring
private theorem polarTranspose (a b : Two K) : polar (fun i j=>a j i) (fun i j=>b j i)=polar a b := by unfold polar;ring

theorem front_eliminants {g t u c : K}
    (paid : pencil g t u (frontVertical g t) (regular g c)) : ∀i j,eliminant i j true g t u=0 := by
  apply common_point (c:=c)
  intro i
  cases i with
  | strict=>exact paid.strict
  | mass=>exact paid.mixedMass
  | clock=>exact paid.mixedClock

theorem rear_eliminants {g t u c : K}
    (paid : pencil g t u (regular g c) (rearVertical g u)) : ∀i j,eliminant i j false g t u=0 := by
  apply common_point (c:=c)
  intro i
  cases i with
  | strict=>exact (detTranspose _).trans paid.strict
  | mass=>exact (polarTranspose _ _).trans paid.mixedMass
  | clock=>exact (polarTranspose _ _).trans paid.mixedClock

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_fourth_clock_eliminants (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      ((F.t=g ∨ F.t=2*g) → ∀i j,eliminant i j true g F.t F.u=0) ∧
      ((F.u=g ∨ F.u=2*g) → ∀i j,eliminant i j false g F.t F.u=0) := by
  obtain ⟨F,h,p,q⟩:=original_one_sided_pencils o w lo ng hd walk
  exact ⟨F,h,fun f=>front_eliminants (p f),fun r=>rear_eliminants (q r)⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid
