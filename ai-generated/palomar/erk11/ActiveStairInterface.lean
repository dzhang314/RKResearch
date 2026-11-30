module

public import NativeOriginalWindow14

public import ActiveWeighted
public import BetaCloneAdjoint
public import BetaLeafPhysical
public import Staircase

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Donor ERKEndpoint ERKEndpoint.Reviewed
open RKResearch
open scoped Matrix
set_option maxRecDepth 25000
set_option maxHeartbeats 230000

noncomputable def DXOn : StageRead ActiveStage ℝ := readActive (deltaβ 0)
noncomputable def DYOn : StageRead ActiveStage ℝ := readActive (deltaβ 1)
noncomputable def xOn (m : Nat) (f : ActiveStage→ℝ) : ℝ := baseOn m f+alphaβ 0 m*DXOn f
noncomputable def yOn (m : Nat) (f : ActiveStage→ℝ) : ℝ := xOn m f+alphaβ 1 m*DYOn f

theorem xOn_eq (m : Nat) (hm:1≤m) (hm3:m≤3) (f : ActiveStage→ℝ) :
    xOn m f=readActive (qβ 1 m) f :=
  (literalCloneUpdate 0 m hm hm3 (extendActive f)).symm
theorem yOn_eq (m : Nat) (hm:1≤m) (hm3:m≤3) (f : ActiveStage→ℝ) :
    yOn m f=readActive (qβ 2 m) f := by
  rw [yOn,xOn_eq m hm hm3]
  exact (literalCloneUpdate 1 m hm hm3 (extendActive f)).symm

theorem q1Supported (m : Nat) (hm:1≤m) (h3:m≤3) : supportedActive (qβ 1 m) :=
  qSupported 1 m hm (by exact h3)
theorem q2Supported (m : Nat) (hm:1≤m) (h3:m≤3) : supportedActive (qβ 2 m) :=
  qSupported 2 m hm (by exact h3)

theorem stageXBase : DXOn (fun _=>1)=0 :=
  (readActive_restriction _ (deltaSupported 0) (1:Fin 17→ℝ)).trans (delta_mass 0)
theorem stageYBase : DYOn (fun _=>1)=0 :=
  (readActive_restriction _ (deltaSupported 1) (1:Fin 17→ℝ)).trans (delta_mass 1)

theorem stageXAdj (t : Tree) :
    DXOn (fun i=>PActive i t)=(t.order:ℝ)*etaRead 0*TOn (fun i=>Tree.profile (PActive i) t) := by
  unfold DXOn TOn
  rw [primitiveReadActive _ (deltaSupported 0),profileReadActive _ thetaSupported,
    deltaAdvancePhysical,←theta_literal]

theorem stageYAdj (t : Tree) :
    DYOn (fun i=>PActive i t)=(t.order:ℝ)*etaRead 1*DXOn (fun i=>Tree.profile (PActive i) t) := by
  unfold DYOn DXOn
  rw [primitiveReadActive _ (deltaSupported 1),profileReadActive _ (deltaSupported 0),
    deltaAdvancePhysical,←delta_x]

theorem stageXLeafClock (f : ActiveStage→ℝ) :
    DXOn (fun i=>cActive i*f i)=xFresh 0*DXOn f+kappaXβ*TOn f := by
  unfold DXOn TOn readActive
  rw [cActive_extended]
  exact deltaXClock _

theorem stageYLeafClock (f : ActiveStage→ℝ) :
    DYOn (fun i=>cActive i*f i)=xFresh 1*DYOn f+kappaYβ*DXOn f := by
  unfold DYOn DXOn readActive
  rw [cActive_extended]
  exact deltaYClock _

theorem stageXWeightedAdj (m : Nat) (hm:1≤m) (h2:m≤2) (t : Tree) :
    xOn m (fun i=>PActive i t)=
      (t.order:ℝ)*baseOn (m+1) (fun i=>Tree.profile (PActive i) t) := by
  rw [xOn_eq m hm (by omega),baseOn,
    primitiveReadActive _ (q1Supported m hm (by omega)),
    profileReadActive _ (q0Supported (m+1) (by omega) (by omega))]
  exact xWeightedAdvance m hm h2 t

theorem stageYWeightedAdj (t : Tree) :
    yOn 1 (fun i=>PActive i t)=(t.order:ℝ)*xOn 2 (fun i=>Tree.profile (PActive i) t) := by
  rw [yOn_eq 1 (by decide) (by decide),xOn_eq 2 (by decide) (by decide),
    primitiveReadActive _ (q2Supported 1 (by decide) (by decide)),
    profileReadActive _ (q1Supported 2 (by decide) (by decide))]
  exact yWeightedAdvance t

theorem stageXWeightedLeaf (m : Nat) (hm:1≤m) (h2:m≤2) (f : ActiveStage→ℝ) :
    xOn m (fun i=>cActive i*f i)=xOn m f-((m+1:Nat):ℝ)*xOn (m+1) f-gammaXβ m*DXOn f := by
  rw [xOn_eq m hm (by omega),xOn_eq m hm (by omega),xOn_eq (m+1) (by omega) (by omega)]
  unfold DXOn readActive
  rw [cActive_extended]
  exact xQLeaf m hm h2 _

theorem stageYWeightedLeaf (f : ActiveStage→ℝ) :
    yOn 1 (fun i=>cActive i*f i)=yOn 1 f-2*yOn 2 f-gammaYβ 1*DYOn f := by
  rw [yOn_eq 1 (by decide) (by decide),yOn_eq 1 (by decide) (by decide),
    yOn_eq 2 (by decide) (by decide)]
  unfold DYOn readActive
  rw [cActive_extended]
  exact yQLeaf _

#print axioms stageYWeightedAdj
end ERKPhysical.BetaTables

