module

public import RKCert.ReviewedNative.SDIRK8ThreeSiteStrictHead
public import RKCert.ReviewedNative.SDIRK8OffcentreOneHop
public import RKCert.ReviewedNative.SDIRK8ThirdFrontiersLive
public import RKCert.ReviewedNative.GradedRowSingletonPower

@[expose] public section

/-! Each off-centre placement forces the two strict-hop read to be
nonzero. The argument uses the two singleton sites physically, one
coordinate at a time, with no right-head calibration or elimination. -/
namespace RKResearch.Certified.Graded.DepthEight.Offcentre
open GradedPathHeight GradedPathHeight.Words ShiftedWords ShiftedProbes Accelerated LostHead
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

theorem double_three (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0)
    (D : Profile (edgeMatrix A g) b 8) (caps : F.EndControls D)
    (four : D.Alone 4 (F.spine.node 4)) (five : D.Alone 5 (F.spine.node 5)) :
    trace g F.leftShift F.rightShift [.hop g,.hop g]≠0 := by
  intro bad
  let N:=edgeMatrix A g
  let H:=high A g F.leftShift
  let R:=low A b g F.rightShift
  have last : R (F.spine.node 5)≠0:=fun z=>(every_cover F o ng D F.rightShift).2
    (D.row_without_site (k:=4) five caps.rear z)
  have nh : D.Col 4 (fw N 1 H):=D.col_power caps.front 1
  have rn : D.Row 4 (bw N 1 R):=D.row_power (c:=4) (n:=1) caps.rear
  have r4:=D.row_step four five caps.rear last (F.spine.edge 4)
  rw [trace_pair_hop o,D.singleton_dot four rn nh] at bad
  have late:=D.col_without_site four nh ((mul_eq_zero.mp bad).resolve_left r4)
  have one:=front_same_cut o ng D F.leftShift F.rightShift late caps.rear
  rw [trace_first_hop o _ _ _ [] (by change 0≤2;decide)] at one
  change R ⬝ᵥ fw N 1 H=0 at one
  rw [D.singleton_dot five caps.rear late] at one
  have move:=D.col_without_site five late ((mul_eq_zero.mp one).resolve_left last)
  exact hopped_front_not_on_three o ng D F.leftShift (k:=6) (by decide) move

theorem double_five (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0)
    (D : Profile (edgeMatrix A g) b 8) (caps : F.EndControls D)
    (first : D.Alone 3 (F.spine.node 3)) (mid : D.Alone 4 (F.spine.node 4)) :
    trace g F.leftShift F.rightShift [.hop g,.hop g]≠0 := by
  intro bad
  let N:=edgeMatrix A g
  let H:=high A g F.leftShift
  let R:=low A b g F.rightShift
  have early : H (F.spine.node 3)≠0:=fun z=>(every_cover F o ng D F.leftShift).1
    (D.col_without_site first caps.front z)
  have nh : D.Col 4 (fw N 1 H):=D.col_power caps.front 1
  have rn : D.Row 4 (bw N 1 R):=D.row_power (c:=4) (n:=1) caps.rear
  have h4:=D.col_step first mid caps.front early (F.spine.edge 3)
  rw [trace_pair_hop o,D.singleton_dot mid rn nh] at bad
  have short:=D.row_without_site (k:=3) mid rn ((mul_eq_zero.mp bad).resolve_right h4)
  have one:=rear_same_cut o ng D F.leftShift F.rightShift caps.front short
  have e:=trace_final_hop o g F.leftShift F.rightShift [] (by change 0≤2;decide)
  change trace g F.leftShift F.rightShift [.hop g]=bw N 1 R ⬝ᵥ H at e
  rw [e,D.singleton_dot first short caps.front] at one
  have move:=D.row_without_site (k:=2) first short ((mul_eq_zero.mp one).resolve_right early)
  exact hopped_rear_not_on_three o ng D F.rightShift move

end RKResearch.Certified.Graded.DepthEight.Offcentre
