module

public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace
public import RKCert.ReviewedNative.SDIRK8DepthEightNoReverseSecond

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.Frame
open GradedPathHeight ShiftedWords ShiftedProbes CubicReads RearRead Accelerated
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def leftShift (F : Frame A b g) := nodes A (F.spine.node 1)-g
def rightShift (F : Frame A b g) := rearShift A g (F.spine.node 7)

structure EndControls (F : Frame A b g) (D : Profile (edgeMatrix A g) b 8) : Prop where
  left_live : F.leftShift≠0
  right_live : F.rightShift≠0
  next_mass : b (F.spine.node 7)≠0
  left_second : nodes A (F.spine.node 2)-g=2*F.leftShift
  right_second : rearShift A g (F.spine.node 6)=2*F.rightShift
  front : D.Col 3 (high A g F.leftShift)
  rear : D.Row 5 (low A b g F.rightShift)

variable [CharZero K]

/-- Both ends are cut on the same original live walk. In particular
the two-edge tests remain valid when a silent extra row is retimed. -/
theorem end_controls (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) {m : Fin 9} (l : 3≤m.val) (h : m.val≤5)
    (D : Profile (edgeMatrix A g) b 8) (others : ∀r : Fin 9,r≠m → D.Alone r.val (F.spine.node r)) :
    F.EndControls D := by
  cases s with
  | zero=>have impossible:=F.width;omega
  | succ n=>
    have side (r : Fin 9) (outside : r.val<3 ∨ 5<r.val) : D.Alone r.val (F.spine.node r):=
      others r (fun e=>by subst r;omega)
    have arr (r : Fin 9) : Arrives (edgeMatrix A g) r.val (F.spine.node r):=by
      rw [←F.spine.front r]
      exact incoming_attained 8 _
    have out (r : Fin 9) : Steps (edgeMatrix A g) b (8-r.val) (F.spine.node r):=by
      rw [←F.spine.rear r]
      exact outgoing_attained F.noNine (F.live _)
    have z:=side 0 (by decide)
    have j:=side 1 (by decide)
    have i:=side 2 (by decide)
    have zz:=side 8 (by decide)
    have jj:=side 7 (by decide)
    have ii:=side 6 (by decide)
    have all:=cover_full o F.width.le lo ng hd D
    have sink:=top_sink D all zz.2.1
    have near:=before_top_only (k:=7) o F.width.le lo ng hd D all zz jj.2.1
    have recv:=true_two_receivers (H:=6) D all zz jj ii.2.1 (out 6)
    have first:=fixed_second_feed o F.width.le lo g ng hd D z j i.1 i.2.1 (arr 1) (arr 2)
    have last:=neighbor_live o F.width.le lo g ng hd sink near
    exact ⟨first.1,last.1,last.2,first.2.1,recv.clock o F.width.le lo ng hd sink near,
      high_support o F.width.le lo g ng hd D z j i (arr 1) (arr 2),
      low_support (H:=5) o F.width.le lo ng hd D zz jj ii (out 6)⟩

end RKResearch.Certified.Graded.DepthEight.Frame
