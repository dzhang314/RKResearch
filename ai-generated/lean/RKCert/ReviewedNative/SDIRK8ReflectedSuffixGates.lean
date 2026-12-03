module

public import RKCert.ReviewedNative.SDIRK8SignedFirstFeedModel
public import RKCert.ReviewedNative.SDIRK8ReflectedCuts2356
public import RKCert.ReviewedNative.SDIRK8ReflectedCuts3456
public import RKCert.ReviewedNative.SDIRK8FirstGate1245
public import RKCert.ReviewedNative.SDIRK8FirstGate1234
public import RKCert.ReviewedNative.SDIRK8FortyTwoFitClocks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords GradedPathHeight GradedPathHeight.Profile FirstFeedCircuit IntegerPolyRootReplay RearRead
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

/-- Fixed height labels give the true seven-edge path and nonzero
tall scalar directly. They need not be the true reversed heights. -/
theorem cover_seven (o : HasOrder 8 A b) (width : s≤10) (D : Profile (edgeMatrix A g) b 7) :
    (∃ q,Steps (edgeMatrix A g) b 7 q) ∧ L g≠0 := by
  have cap : Fintype.card (Fin s)≤10:=by simpa only [Fintype.card_fin] using width
  refine ⟨seven_always o cap g,?_⟩
  intro zero
  obtain ⟨q,path⟩:=eight_at_tall_root o cap g zero
  have high:=(D.steps_bound path).2
  omega

/-- A cover with original singleton heights 2,3,5,6,7 does not
support ordinary order eight. No full output-support or first-height
clock assumption is needed. -/
theorem no_reflected_1245 (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) {i j k u z : Fin s}
    (two : D.Alone 2 i) (three : D.Alone 3 j) (five : D.Alone 5 k)
    (six : D.Alone 6 u) (seven : D.Alone 7 z) : False := by
  obtain ⟨walk,tall⟩:=cover_seven o width D
  have feed:=signed_first_feed_model o width low nz hd seven six five walk
  have original:=five_rows_at_cuts o g D (by decide : 2<3) (by decide : 3<5) (by decide : 5<6)
    two three five six
  exact heightGate1245 g _ _ _ _ nz tall (Mirror.cuts2356 g _ _ _ _ original) feed

/-- In the other signed singleton suffix only the old degree-42
field remains. All four reflected physical clocks are determined by
the diagonal (three by denominator-free field expressions, one by its
affine relation). This is still a necessary condition, not existence. -/
theorem reflected_1234_fit (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) {i j k u z : Fin s}
    (three : D.Alone 3 i) (four : D.Alone 4 j) (five : D.Alone 5 k)
    (six : D.Alone 6 u) (seven : D.Alone 7 z) :
    eval d42 g=0 ∧ rearShift A g k=2*rearShift A g u ∧
    (carrierScale:K)*(1-nodes A u)=eval (clockNum 1) g ∧
    (carrierScale:K)*(1-nodes A j)=eval (clockNum 3) g ∧
    (carrierScale:K)*(1-nodes A i)=eval (clockNum 4) g := by
  obtain ⟨walk,tall⟩:=cover_seven o width D
  have feed:=signed_first_feed_model o width low nz hd seven six five walk
  have original:=five_rows_at_cuts o g D (by decide : 3<4) (by decide : 4<5) (by decide : 5<6)
    three four five six
  have rows:=Mirror.cuts3456 g _ _ _ _ original
  have root:=heightGate1234 g _ _ _ _ nz tall rows feed
  obtain ⟨p,path⟩:=walk
  obtain ⟨a,c,aa,la,ac,lc,tap⟩:=D.edge_at_level path 5 (by decide)
  rw [five.2.2 a aa la,six.2.2 c ac lc] at tap
  exact ⟨root,fifth_feed_clock o width low nz hd seven six five.2.1 tap,
    fit_clocks g _ _ _ _ root rows feed⟩

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
