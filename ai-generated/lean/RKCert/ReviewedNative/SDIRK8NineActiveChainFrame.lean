module

public import RKCert.ReviewedNative.GradedFullChainProfile
public import RKCert.ReviewedNative.SDIRK8AcceleratedSpineEnds

@[expose] public section

/-! A physical frame for the genuine nine-edge alternative, rather than
a depth-eight extra-row cover; every node has its chronological index. -/
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords DepthEight.Accelerated CubicReads RearRead
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

structure Frame (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K) where
  width : s=10
  spine : FullSpine (edgeMatrix A g) b 9
  cover : Profile (edgeMatrix A g) b 9
  index : ∀t,(spine.node t).val=t.val
  all : ∀i,∃t,spine.node t=i
  alone : ∀t,cover.Alone t.val (spine.node t)

theorem physical_frame (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    Nonempty (Frame A b g) := by
  obtain ⟨j,walk⟩:=walk
  have strict (i k : Fin s) (nz : edgeMatrix A g i k≠0) : k < i :=
    (IntegralWord.Delayed.BlindProducts.original_forward_edge lo hd nz).1
  obtain ⟨width,P,labels,all,alone⟩:=chronological_chain (H:=9) w strict walk
  exact ⟨⟨width,P,chronological (b:=b) (H:=9) w strict,labels,all,alone⟩⟩

namespace Frame
def t (F : Frame A b g) := nodes A (F.spine.node 1)-g
def u (F : Frame A b g) := rearShift A g (F.spine.node 8)
def frontHead (F : Frame A b g) := high A g F.t
def rearHead (F : Frame A b g) := low A b g F.u

structure Ends (F : Frame A b g) : Prop where
  live_front : F.t≠0
  live_rear : F.u≠0
  live_neighbor : b (F.spine.node 8)≠0
  front_clock : nodes A (F.spine.node 2)-g=2*F.t
  rear_clock : rearShift A g (F.spine.node 7)=2*F.u
  front : F.cover.Col 3 F.frontHead
  rear : F.cover.Row 6 F.rearHead

theorem ends [CharZero K] (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) : F.Ends := by
  cases s with
  | zero=>have impossible:=F.width;omega
  | succ n=>
    let p:=F.spine.node
    have a1 : Arrives (edgeMatrix A g) 1 (p 1):=⟨p 0,F.spine.edge 0,trivial⟩
    have a2 : Arrives (edgeMatrix A g) 2 (p 2):=⟨p 1,F.spine.edge 1,a1⟩
    have r2 : Steps (edgeMatrix A g) b 2 (p 7):=
      ⟨p 8,F.spine.edge 7,p 9,F.spine.edge 8,F.spine.terminal⟩
    have every:=cover_full o F.width.le lo ng hd F.cover
    have sink:=top_sink F.cover every (F.alone 9).2.1
    have near:=before_top_only (k:=8) o F.width.le lo ng hd F.cover every (F.alone 9) (F.alone 8).2.1
    have recv:=true_two_receivers (H:=7) F.cover every (F.alone 9) (F.alone 8) (F.alone 7).2.1 r2
    have first:=fixed_second_feed o F.width.le lo g ng hd F.cover (F.alone 0) (F.alone 1)
      (F.alone 2).1 (F.alone 2).2.1 a1 a2
    have last:=neighbor_live o F.width.le lo g ng hd sink near
    exact ⟨first.1,last.1,last.2,first.2.1,recv.clock o F.width.le lo ng hd sink near,
      high_support o F.width.le lo g ng hd F.cover (F.alone 0) (F.alone 1) (F.alone 2) a1 a2,
      low_support (H:=6) o F.width.le lo ng hd F.cover (F.alone 9) (F.alone 8) (F.alone 7) r2⟩

end Frame
end RKResearch.Certified.Graded.DepthNine
