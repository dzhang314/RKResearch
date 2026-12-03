module

public import RKCert.ReviewedNative.SDIRK8VerticalHeadLine
public import RKCert.ReviewedNative.SDIRK8NineOriginalHeadsLive
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A vertical ratio fixes the fourth original clock, separately on the
ordinary and genuinely signed ends. The resulting two original carrier
columns are proportional, not automatically independent. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords FrontRead RearRead CubicReads DelayedRatio
open scoped Matrix
variable {I K : Type*} [Field K]

def VerticalReads (M : (I→K)→ₗ[K](I→K)) (h v : I→K) (g t : K) : Prop :=
  (t=g → ∀i,(h i-g)*v i=2*M v i) ∧ (t=2*g → ∀i,h i*v i=M v i)

theorem OpeningLaws.vertical_reads {M : (I→K)→ₗ[K](I→K)} {h z : I→K} {g t : K}
    (p : OpeningLaws M h z g t) : VerticalReads M h (rawHead M h z g t) g t := by
  constructor
  · intro ht
    subst t
    exact vertical_one M h z g p.seed p.line
  · intro ht
    subst t
    exact vertical_two M h z g p.seed p.line

theorem local_vertical_clock {M : (I→K)→ₗ[K](I→K)} {h v : I→K} {g t : K} {i : I}
    (p : VerticalReads M h v g t) (zero : M v i=0) (live : v i≠0) :
    (t=g → h i+g=2*g) ∧ (t=2*g → h i+g=g) := by
  constructor
  · intro eq
    have r:=p.1 eq i
    rw [zero,mul_zero] at r
    have z:=(mul_eq_zero.mp r).resolve_right live
    linear_combination z
  · intro eq
    have r:=(p.2 eq i).trans zero
    rw [(mul_eq_zero.mp r).resolve_right live,zero_add]

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem true_vertical_ends (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) :
    VerticalReads (hop A g) (shift A g) F.frontHead g F.t ∧
    VerticalReads (reverseStep A g) (rearShift A g) F.rearHead g F.u := by
  have f:=(F.original_front_laws o lo ng hd h).vertical_reads
  have r:=(F.original_rear_laws o lo ng hd).vertical_reads
  rw [F.genuine_front_head] at f
  rw [F.genuine_rear_head] at r
  exact ⟨f,r⟩

theorem physical_fourth_verticals (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      (F.t=g → nodes A (F.spine.node 3)=2*g) ∧ (F.t=2*g → nodes A (F.spine.node 3)=g) ∧
      (F.u=g → 1-nodes A (F.spine.node 6)=2*g) ∧ (F.u=2*g → 1-nodes A (F.spine.node 6)=g) := by
  obtain ⟨F,h,early,late,_⟩:=original_full_chain_heads_live o w lo ng hd walk
  obtain ⟨f,r⟩:=F.true_vertical_ends o lo ng hd h
  have next : F.cover.Col 4 (hop A g F.frontHead):=by
    rw [hop,mat_apply]
    simpa only [pow_one] using F.cover.col_power h.front 1
  have prev : F.cover.Row 5 (reverseStep A g F.rearHead):=by
    rw [←row_one_is_step]
    exact F.cover.row_power (c:=5) (n:=1) h.rear
  have fz : hop A g F.frontHead (F.spine.node 3)=0:=by
    by_contra v
    have upper:=next _ (F.alone 3).1 v
    rw [(F.alone 3).2.1] at upper
    exact (by decide : ¬4≤(3:ℕ)) upper
  have rz : reverseStep A g F.rearHead (F.spine.node 6)=0:=by
    by_contra v
    have lower:=(prev _ v).2
    rw [(F.alone 6).2.1] at lower
    exact (by decide : ¬6≤(5:ℕ)) lower
  have front:=local_vertical_clock f fz early
  have rear:=local_vertical_clock r rz late
  have fc : shift A g (F.spine.node 3)+g=nodes A (F.spine.node 3):=by
    change nodes A _-g*1+g=_
    ring
  have rc : rearShift A g (F.spine.node 6)+g=1-nodes A (F.spine.node 6):=by
    unfold rearShift
    ring
  rw [fc] at front
  rw [rc] at rear
  exact ⟨F,h,front.1,front.2,rear.1,rear.2⟩

end RKResearch.Certified.Graded.DepthNine.Frame
