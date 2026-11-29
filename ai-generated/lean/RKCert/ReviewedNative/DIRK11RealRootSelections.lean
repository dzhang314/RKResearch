module

public import RKCert.ReviewedNative.DIRK11RealRootBracketData

@[expose] public section
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix
open Set
open scoped Polynomial
set_option maxRecDepth 6000

noncomputable def QZ (z : ℝ) := Q ⟨z,0,0,0,0,0⟩
noncomputable def PZA (z a : ℝ) := P ⟨z,a,0,0,0,0⟩
noncomputable def FZAP (z a p : ℝ) := F ⟨z,a,p,0,0,0⟩

def FullZ : Box := FullQSlope.b0
def FullA : Box := FullQSlope.b1
def FullP : Box := FullQSlope.b2
def FullR : Box := FullQSlope.b3
def LeftZ : Box := LeftQSlope.b0
def LeftA : Box := LeftQSlope.b1
def LeftP : Box := LeftQSlope.b2
def LeftR : Box := LeftQSlope.b3
def RightZ : Box := RightQSlope.b0
def RightA : Box := RightQSlope.b1
def RightP : Box := RightQSlope.b2
def RightR : Box := RightQSlope.b3
theorem FullQRoot (z : ℝ) (hz : FullZ.covers z) :
    ∃! x : Icc FullA.lowerPoint FullA.upperPoint, (QZ z).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, FullA.lowerPoint, FullP.lowerPoint, FullR.lowerPoint, FullA.lowerPoint,FullA.lowerPoint⟩
  change ∃! x : Icc FullA.lowerPoint FullA.upperPoint, (Q m).eval (x:ℝ)=0
  unfold Q
  apply quartic_root_in_box (v69 m) (v70 m) (v71 m) (v72 m) (v16 m) FullA (by decide +kernel)
  · have left := FullQLow.sign (x:=m)
      ⟨hz, (FullA.lower_covers (by decide +kernel)), (FullP.lower_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel)), (FullQLow.b754.lower_covers (by decide +kernel)), (FullA.lower_covers (by decide +kernel))⟩
    have right := FullQHigh.sign (x:=⟨z, FullA.lowerPoint, FullP.lowerPoint, FullR.lowerPoint, FullA.upperPoint,FullA.lowerPoint⟩)
      ⟨hz, (FullA.lower_covers (by decide +kernel)), (FullP.lower_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel)), (FullQHigh.b754.upper_covers (by decide +kernel)), (FullA.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_neg_of_pos left right
  · intro u v hu hv
    exact (FullQSlope.sign (x:=⟨z, FullA.lowerPoint, FullP.lowerPoint, FullR.lowerPoint,u,v⟩) ⟨hz, (FullA.lower_covers (by decide +kernel)), (FullP.lower_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel)),hu,hv⟩).ne'

theorem LeftQRoot (z : ℝ) (hz : LeftZ.covers z) :
    ∃! x : Icc LeftA.lowerPoint LeftA.upperPoint, (QZ z).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, LeftA.lowerPoint, LeftP.lowerPoint, LeftR.lowerPoint, LeftA.lowerPoint,LeftA.lowerPoint⟩
  change ∃! x : Icc LeftA.lowerPoint LeftA.upperPoint, (Q m).eval (x:ℝ)=0
  unfold Q
  apply quartic_root_in_box (v69 m) (v70 m) (v71 m) (v72 m) (v16 m) LeftA (by decide +kernel)
  · have left := LeftQLow.sign (x:=m)
      ⟨hz, (LeftA.lower_covers (by decide +kernel)), (LeftP.lower_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel)), (LeftQLow.b754.lower_covers (by decide +kernel)), (LeftA.lower_covers (by decide +kernel))⟩
    have right := LeftQHigh.sign (x:=⟨z, LeftA.lowerPoint, LeftP.lowerPoint, LeftR.lowerPoint, LeftA.upperPoint,LeftA.lowerPoint⟩)
      ⟨hz, (LeftA.lower_covers (by decide +kernel)), (LeftP.lower_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel)), (LeftQHigh.b754.upper_covers (by decide +kernel)), (LeftA.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_neg_of_pos left right
  · intro u v hu hv
    exact (LeftQSlope.sign (x:=⟨z, LeftA.lowerPoint, LeftP.lowerPoint, LeftR.lowerPoint,u,v⟩) ⟨hz, (LeftA.lower_covers (by decide +kernel)), (LeftP.lower_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel)),hu,hv⟩).ne'

theorem RightQRoot (z : ℝ) (hz : RightZ.covers z) :
    ∃! x : Icc RightA.lowerPoint RightA.upperPoint, (QZ z).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, RightA.lowerPoint, RightP.lowerPoint, RightR.lowerPoint, RightA.lowerPoint,RightA.lowerPoint⟩
  change ∃! x : Icc RightA.lowerPoint RightA.upperPoint, (Q m).eval (x:ℝ)=0
  unfold Q
  apply quartic_root_in_box (v69 m) (v70 m) (v71 m) (v72 m) (v16 m) RightA (by decide +kernel)
  · have left := RightQLow.sign (x:=m)
      ⟨hz, (RightA.lower_covers (by decide +kernel)), (RightP.lower_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel)), (RightQLow.b754.lower_covers (by decide +kernel)), (RightA.lower_covers (by decide +kernel))⟩
    have right := RightQHigh.sign (x:=⟨z, RightA.lowerPoint, RightP.lowerPoint, RightR.lowerPoint, RightA.upperPoint,RightA.lowerPoint⟩)
      ⟨hz, (RightA.lower_covers (by decide +kernel)), (RightP.lower_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel)), (RightQHigh.b754.upper_covers (by decide +kernel)), (RightA.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_neg_of_pos left right
  · intro u v hu hv
    exact (RightQSlope.sign (x:=⟨z, RightA.lowerPoint, RightP.lowerPoint, RightR.lowerPoint,u,v⟩) ⟨hz, (RightA.lower_covers (by decide +kernel)), (RightP.lower_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel)),hu,hv⟩).ne'

theorem continuousQ {X : Type*} [TopologicalSpace X]
    (z w : X→ℝ) (cz : Continuous z) (cw : Continuous w)
    (hz : ∀ i, FullZ.covers (z i)) (hw : ∀ i, FullA.covers (w i)) :
    Continuous (fun i => (QZ (z i)).eval (w i)) :=
  FullQSlope.continuity (f:=fun i => ⟨z i, FullA.lowerPoint, FullP.lowerPoint, FullR.lowerPoint, w i, w i⟩)
    cz continuous_const continuous_const continuous_const cw cw (fun i => ⟨hz i, FullA.lower_covers (by decide +kernel), FullP.lower_covers (by decide +kernel), FullR.lower_covers (by decide +kernel), hw i, hw i⟩)

theorem FullPRoot (z a : ℝ) (hz : FullZ.covers z) (ha : FullA.covers a) :
    ∃! x : Icc FullP.lowerPoint FullP.upperPoint, (PZA z a).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, a, FullP.lowerPoint, FullR.lowerPoint, FullP.lowerPoint,FullP.lowerPoint⟩
  change ∃! x : Icc FullP.lowerPoint FullP.upperPoint, (P m).eval (x:ℝ)=0
  unfold P
  apply quartic_root_in_box (v81 m) (v90 m) (v97 m) (v16 m) (v4 m) FullP (by decide +kernel)
  · have left := FullPLow.sign (x:=m)
      ⟨hz, ha, (FullP.lower_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel)), (FullPLow.b754.lower_covers (by decide +kernel)), (FullP.lower_covers (by decide +kernel))⟩
    have right := FullPHigh.sign (x:=⟨z, a, FullP.lowerPoint, FullR.lowerPoint, FullP.upperPoint,FullP.lowerPoint⟩)
      ⟨hz, ha, (FullP.lower_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel)), (FullPHigh.b754.upper_covers (by decide +kernel)), (FullP.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_pos_of_neg left right
  · intro u v hu hv
    exact (FullPSlope.sign (x:=⟨z, a, FullP.lowerPoint, FullR.lowerPoint,u,v⟩) ⟨hz, ha, (FullP.lower_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel)),hu,hv⟩).ne

theorem LeftPRoot (z a : ℝ) (hz : LeftZ.covers z) (ha : LeftA.covers a) :
    ∃! x : Icc LeftP.lowerPoint LeftP.upperPoint, (PZA z a).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, a, LeftP.lowerPoint, LeftR.lowerPoint, LeftP.lowerPoint,LeftP.lowerPoint⟩
  change ∃! x : Icc LeftP.lowerPoint LeftP.upperPoint, (P m).eval (x:ℝ)=0
  unfold P
  apply quartic_root_in_box (v81 m) (v90 m) (v97 m) (v16 m) (v4 m) LeftP (by decide +kernel)
  · have left := LeftPLow.sign (x:=m)
      ⟨hz, ha, (LeftP.lower_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel)), (LeftPLow.b754.lower_covers (by decide +kernel)), (LeftP.lower_covers (by decide +kernel))⟩
    have right := LeftPHigh.sign (x:=⟨z, a, LeftP.lowerPoint, LeftR.lowerPoint, LeftP.upperPoint,LeftP.lowerPoint⟩)
      ⟨hz, ha, (LeftP.lower_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel)), (LeftPHigh.b754.upper_covers (by decide +kernel)), (LeftP.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_pos_of_neg left right
  · intro u v hu hv
    exact (LeftPSlope.sign (x:=⟨z, a, LeftP.lowerPoint, LeftR.lowerPoint,u,v⟩) ⟨hz, ha, (LeftP.lower_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel)),hu,hv⟩).ne

theorem RightPRoot (z a : ℝ) (hz : RightZ.covers z) (ha : RightA.covers a) :
    ∃! x : Icc RightP.lowerPoint RightP.upperPoint, (PZA z a).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, a, RightP.lowerPoint, RightR.lowerPoint, RightP.lowerPoint,RightP.lowerPoint⟩
  change ∃! x : Icc RightP.lowerPoint RightP.upperPoint, (P m).eval (x:ℝ)=0
  unfold P
  apply quartic_root_in_box (v81 m) (v90 m) (v97 m) (v16 m) (v4 m) RightP (by decide +kernel)
  · have left := RightPLow.sign (x:=m)
      ⟨hz, ha, (RightP.lower_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel)), (RightPLow.b754.lower_covers (by decide +kernel)), (RightP.lower_covers (by decide +kernel))⟩
    have right := RightPHigh.sign (x:=⟨z, a, RightP.lowerPoint, RightR.lowerPoint, RightP.upperPoint,RightP.lowerPoint⟩)
      ⟨hz, ha, (RightP.lower_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel)), (RightPHigh.b754.upper_covers (by decide +kernel)), (RightP.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_pos_of_neg left right
  · intro u v hu hv
    exact (RightPSlope.sign (x:=⟨z, a, RightP.lowerPoint, RightR.lowerPoint,u,v⟩) ⟨hz, ha, (RightP.lower_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel)),hu,hv⟩).ne

theorem continuousP {X : Type*} [TopologicalSpace X]
    (z a w : X→ℝ) (cz : Continuous z) (ca : Continuous a) (cw : Continuous w)
    (hz : ∀ i, FullZ.covers (z i)) (ha : ∀ i, FullA.covers (a i)) (hw : ∀ i, FullP.covers (w i)) :
    Continuous (fun i => (PZA (z i) (a i)).eval (w i)) :=
  FullPSlope.continuity (f:=fun i => ⟨z i, a i, FullP.lowerPoint, FullR.lowerPoint, w i, w i⟩)
    cz ca continuous_const continuous_const cw cw (fun i => ⟨hz i, ha i, FullP.lower_covers (by decide +kernel), FullR.lower_covers (by decide +kernel), hw i, hw i⟩)

theorem FullFRoot (z a p : ℝ) (hz : FullZ.covers z) (ha : FullA.covers a) (hp : FullP.covers p) :
    ∃! x : Icc FullR.lowerPoint FullR.upperPoint, (FZAP z a p).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, a, p, FullR.lowerPoint, FullR.lowerPoint,FullR.lowerPoint⟩
  change ∃! x : Icc FullR.lowerPoint FullR.upperPoint, (F m).eval (x:ℝ)=0
  unfold F
  apply quartic_root_in_box (v164 m) (v165 m) (v166 m) (v167 m) (v4 m) FullR (by decide +kernel)
  · have left := FullFLow.sign (x:=m)
      ⟨hz, ha, hp, (FullR.lower_covers (by decide +kernel)), (FullFLow.b754.lower_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel))⟩
    have right := FullFHigh.sign (x:=⟨z, a, p, FullR.lowerPoint, FullR.upperPoint,FullR.lowerPoint⟩)
      ⟨hz, ha, hp, (FullR.lower_covers (by decide +kernel)), (FullFHigh.b754.upper_covers (by decide +kernel)), (FullR.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_neg_of_pos left right
  · intro u v hu hv
    exact (FullFSlope.sign (x:=⟨z, a, p, FullR.lowerPoint,u,v⟩) ⟨hz, ha, hp, (FullR.lower_covers (by decide +kernel)),hu,hv⟩).ne'

theorem LeftFRoot (z a p : ℝ) (hz : LeftZ.covers z) (ha : LeftA.covers a) (hp : LeftP.covers p) :
    ∃! x : Icc LeftR.lowerPoint LeftR.upperPoint, (FZAP z a p).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, a, p, LeftR.lowerPoint, LeftR.lowerPoint,LeftR.lowerPoint⟩
  change ∃! x : Icc LeftR.lowerPoint LeftR.upperPoint, (F m).eval (x:ℝ)=0
  unfold F
  apply quartic_root_in_box (v164 m) (v165 m) (v166 m) (v167 m) (v4 m) LeftR (by decide +kernel)
  · have left := LeftFLow.sign (x:=m)
      ⟨hz, ha, hp, (LeftR.lower_covers (by decide +kernel)), (LeftFLow.b754.lower_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel))⟩
    have right := LeftFHigh.sign (x:=⟨z, a, p, LeftR.lowerPoint, LeftR.upperPoint,LeftR.lowerPoint⟩)
      ⟨hz, ha, hp, (LeftR.lower_covers (by decide +kernel)), (LeftFHigh.b754.upper_covers (by decide +kernel)), (LeftR.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_neg_of_pos left right
  · intro u v hu hv
    exact (LeftFSlope.sign (x:=⟨z, a, p, LeftR.lowerPoint,u,v⟩) ⟨hz, ha, hp, (LeftR.lower_covers (by decide +kernel)),hu,hv⟩).ne'

theorem RightFRoot (z a p : ℝ) (hz : RightZ.covers z) (ha : RightA.covers a) (hp : RightP.covers p) :
    ∃! x : Icc RightR.lowerPoint RightR.upperPoint, (FZAP z a p).eval (x:ℝ)=0 := by
  let m : Inputs := ⟨z, a, p, RightR.lowerPoint, RightR.lowerPoint,RightR.lowerPoint⟩
  change ∃! x : Icc RightR.lowerPoint RightR.upperPoint, (F m).eval (x:ℝ)=0
  unfold F
  apply quartic_root_in_box (v164 m) (v165 m) (v166 m) (v167 m) (v4 m) RightR (by decide +kernel)
  · have left := RightFLow.sign (x:=m)
      ⟨hz, ha, hp, (RightR.lower_covers (by decide +kernel)), (RightFLow.b754.lower_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel))⟩
    have right := RightFHigh.sign (x:=⟨z, a, p, RightR.lowerPoint, RightR.upperPoint,RightR.lowerPoint⟩)
      ⟨hz, ha, hp, (RightR.lower_covers (by decide +kernel)), (RightFHigh.b754.upper_covers (by decide +kernel)), (RightR.lower_covers (by decide +kernel))⟩
    exact mul_neg_of_neg_of_pos left right
  · intro u v hu hv
    exact (RightFSlope.sign (x:=⟨z, a, p, RightR.lowerPoint,u,v⟩) ⟨hz, ha, hp, (RightR.lower_covers (by decide +kernel)),hu,hv⟩).ne'

theorem continuousF {X : Type*} [TopologicalSpace X]
    (z a p w : X→ℝ) (cz : Continuous z) (ca : Continuous a) (cp : Continuous p) (cw : Continuous w)
    (hz : ∀ i, FullZ.covers (z i)) (ha : ∀ i, FullA.covers (a i)) (hp : ∀ i, FullP.covers (p i)) (hw : ∀ i, FullR.covers (w i)) :
    Continuous (fun i => (FZAP (z i) (a i) (p i)).eval (w i)) :=
  FullFSlope.continuity (f:=fun i => ⟨z i, a i, p i, FullR.lowerPoint, w i, w i⟩)
    cz ca cp continuous_const cw cw (fun i => ⟨hz i, ha i, hp i, FullR.lower_covers (by decide +kernel), hw i, hw i⟩)

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.FullFRoot
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.RightFRoot
