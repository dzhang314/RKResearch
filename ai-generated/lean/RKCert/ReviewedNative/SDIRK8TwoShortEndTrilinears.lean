module

public import RKCert.ReviewedNative.SDIRK8FiveFlagHomogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.FiveFlag
open GradedPathHeight ShiftedWords Accelerated CubicReads CenteredRead
variable {K : Type*} [Field K]

def placement (long : Bool) := if long then Placement.late else Placement.early

def directional (long : Bool) (g t u D A : K) :=
  homogeneous (front g t) long D A (1-g-2*u) (1-g-u)

/-- The forward normalized numerator is the derivative-free read at
the first original singleton; the reflected one is D minus the read
at the last original singleton. -/
def Both (long : Bool) (g t u : K) : Prop :=
  let W:=(placement long).window g
  let D:=W.denom g t u
  directional long g t u D (W.front g t u)=0 ∧ directional (!long) g u t D (D-W.rear g t u)=0

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

omit [CharZero K] in
theorem far_clocks (F : Frame A b g) {m : Fin 9} (z : F.MiddleReads m) :
    levelClock F 6=1-g-2*F.rightShift ∧ levelClock F 7=1-g-F.rightShift ∧
    1-levelClock F 2=1-g-2*F.leftShift ∧ 1-levelClock F 1=1-g-F.leftShift := by
  have left:=z.twice.1
  have right:=z.twice.2
  change 1-g-levelClock F 6=2*F.rightShift at right
  change levelClock F 2-g=2*F.leftShift at left
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -right
  · change levelClock F 7=1-g-(1-g-levelClock F 7)
    ring
  · linear_combination -left
  · change 1-levelClock F 1=1-g-(levelClock F 1-g)
    ring

theorem both_at (F : Frame A b g) (long : Bool) (z : Flags F (placement long).level)
    (m : F.MiddleReads (placement long).level) : Both long g F.leftShift F.rightShift := by
  have cut : phi (front g F.leftShift) long (levelClock F (placement long).first) (levelClock F 6) (levelClock F 7)=0 ∧
      phi (front g F.rightShift) (!long) (1-levelClock F (placement long).last) (1-levelClock F 2) (1-levelClock F 1)=0:=by
    cases long
    · exact marks3 F z
    · exact marks5 F z
  have clocks:=far_clocks F m
  rw [clocks.1,clocks.2.1,clocks.2.2.1,clocks.2.2.2] at cut
  have p:=actual_marks F (placement long) m
  let W:=(placement long).window g
  let D:=W.denom g F.leftShift F.rightShift
  have mirror : D-W.rear g F.leftShift F.rightShift=(1-levelClock F (placement long).last)*D:=by
    rw [show W.rear g F.leftShift F.rightShift=levelClock F (placement long).last*D from p.two]
    ring
  change homogeneous _ long D (W.front _ _ _) _ _=0 ∧ homogeneous _ (!long) D (D-W.rear _ _ _) _ _=0
  rw [scale_phi _ _ _ _ _ _ _ _ p.one,scale_phi _ _ _ _ _ _ _ _ mirror,cut.1,cut.2,mul_zero]
  exact ⟨rfl,rfl⟩

theorem attained_both (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (long : Bool) (l : F.incoming≤(placement long).level.val)
    (r : (placement long).level.val+F.outgoing≤8) : Both long g F.leftShift F.rightShift := by
  have c : 3≤(placement long).level.val ∧ (placement long).level.val≤5:=by cases long <;> decide
  exact both_at F long (at_placement F o lo ng hd _ c.1 c.2 l r) (F.every_middle o lo ng hd _ c.1 c.2 l r)

/-- At either attained off-centre middle placement, both actual
one-sided trilinear determinants vanish in homogeneous form. -/
theorem physical_trilinears (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,∀long : Bool,F.incoming≤(placement long).level.val →
      (placement long).level.val+F.outgoing≤8 → Both long g F.leftShift F.rightShift := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  exact ⟨F,attained_both F o lo ng hd⟩

end RKResearch.Certified.Graded.DepthEight.FiveFlag
