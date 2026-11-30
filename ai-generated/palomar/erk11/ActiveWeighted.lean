
module

public import BetaCloneFrame
public import DonorFront

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Donor FinalQuadratic Finset
open ERKEndpoint ERKEndpoint.Reviewed
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 140000

def oldActive (i : Fin 17) : Prop := eligible i ∧ i.val<16
instance oldActiveDec (i : Fin 17) : Decidable (oldActive i) := by unfold oldActive;infer_instance
abbrev ActiveStage := {i : Fin 17 // oldActive i}

noncomputable def extendActive (f : ActiveStage→ℝ) (i : Fin 17) : ℝ :=
  if h : oldActive i then f ⟨i,h⟩ else 0
noncomputable def readActive (w : Fin 17→ℝ) (f : ActiveStage→ℝ) : ℝ :=
  w ⬝ᵥ extendActive f

def supportedActive (w : Fin 17→ℝ) : Prop :=
  ∀ i:Fin 17,¬oldActive i→w i=0

noncomputable def cActive (i : ActiveStage) : ℝ := clock i.val
noncomputable def PActive (i : ActiveStage) (t : Tree) : ℝ := incoming A i.val (toRK t)

theorem readActive_restriction (w : Fin 17→ℝ) (hw:supportedActive w) (f : Fin 17→ℝ) :
    readActive w (fun i=>f i.val)=w ⬝ᵥ f := by
  simp only [readActive,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : oldActive i
  · simp only [extendActive,dite_eq_left h]
  · rw [hw i h,zero_mul,zero_mul]

theorem cActive_extended (f : ActiveStage→ℝ) :
    extendActive (fun i=>cActive i*f i)=(fun j=>clock j*extendActive f j) := by
  funext j
  by_cases h : oldActive j
  · simp only [extendActive,dite_eq_left h,cActive]
  · simp only [extendActive,dite_eq_right h,mul_zero]

theorem primitiveSmallActive (t : Tree) (ht:t.order<5) (i : ActiveStage) :
    PActive i t=(cActive i)^t.order := by
  change incoming A i.val (toRK t)=clock i.val^t.order
  have h := throughY t (by omega) i.val i.property.1 i.property.2
  rw [amplitude,lowAmplitude_small t ht,mul_zero,zero_mul,add_zero] at h
  exact h

theorem profileReadActive (w : Fin 17→ℝ) (hw:supportedActive w) (t : Tree) :
    readActive w (fun i=>Tree.profile (PActive i) t)=w ⬝ᵥ allProfile t := by
  have h :
      (fun i:ActiveStage=>Tree.profile (PActive i) t)=fun i:ActiveStage=>allProfile t i.val := by
    funext i
    exact profile_eq A i.val t
  rw [h,readActive_restriction w hw]

theorem primitiveReadActive (w : Fin 17→ℝ) (hw:supportedActive w) (t : Tree) :
    readActive w (fun i=>PActive i t)=w ⬝ᵥ allProfile (.graft .leaf t) := by
  exact (readActive_restriction w hw (fun j=>incoming A j (toRK t))).trans
    (congrArg (fun z:Fin 17→ℝ=>w⬝ᵥz) (normalizedUnary t).symm)

theorem qSupported (r : Fin 3) (m : Nat) (hm:1≤m)
    (paid:m≤(if r.val=0 then 5 else 3)) : supportedActive (qβ r m) := by
  intro i hi
  by_cases late : 14+r.val ≤ i.val
  · exact qβ_late r m i late
  · have hr := r.isLt
    have ns : i.val<16 := by omega
    have e : ¬eligible i := fun ok=>hi ⟨ok,ns⟩
    have h0 : 0 < i.val ∧ i.val < 6 := by unfold eligible at e;omega
    exact qβ_rough r m hm paid i h0.1 h0.2

theorem thetaSupported : supportedActive theta := by
  intro i hi
  by_cases late : 14 ≤ i.val
  · exact theta_late i late
  · have hn : ¬eligible i := fun e=>hi ⟨e,by omega⟩
    exact theta_rough i hn

theorem lambdaSupported : supportedActive lambda := by
  intro i hi
  by_cases late : 14 ≤ i.val
  · exact lambda_bottom i (Or.inl late)
  · exact lambda_bottom i (Or.inr (fun e=>hi ⟨e,by omega⟩))

theorem pickSupported (r : Fin 2) : supportedActive (cloneOld r) := by
  intro i no
  have hIdx : (cloneIdx r).val=14+r.val := rfl
  have ri := r.isLt
  by_cases late : 14+r.val ≤ i.val
  · simp only [cloneOld,hIdx,ite_eq_right (Nat.not_lt.mpr late)]
  · have hn : i.val < 16 := by omega
    have nE : ¬eligible i := fun ok=>no ⟨ok,hn⟩
    have q : 0 < i.val ∧ i.val < 6 := by unfold eligible at nE;omega
    simp only [cloneOld,hIdx,ite_eq_left (Nat.lt_of_not_ge late)]
    rw [nativeLift r i.val (Nat.lt_of_not_ge late)]
    simp only [liftReal,ite_eq_right (Nat.ne_of_gt q.1),ite_eq_left q.2]

theorem deltaSupported (r : Fin 2) : supportedActive (deltaβ r) := by
  intro i hi
  have ha : oldActive (cloneIdx r) := by
    have hr:=r.isLt
    change (14+r.val=0∨6≤14+r.val) ∧ 14+r.val < 16
    omega
  have hn : i≠cloneIdx r := fun eq=>hi (by rw [eq];exact ha)
  simp only [deltaβ,Pi.sub_apply,cloneAtom,ite_eq_right hn,pickSupported r i hi,sub_self]

#print axioms profileReadActive
#print axioms deltaSupported
end ERKPhysical.BetaTables

