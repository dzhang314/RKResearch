module

public import DonorTapeInstances
public import DonorSchurCode

@[expose] public section

namespace ERKPhysical.Donor
open Cards ClockMesh NativeScalar Finset
open scoped Matrix
set_option maxRecDepth 8500
set_option maxHeartbeats 900000

private theorem actualU : clock 12=v (donorNode[(12:Fin 17).val]!) := c12
private theorem actualT : clock 11=v (donorNode[(11:Fin 17).val]!) := c11

private theorem leftSem (i : Nat) (j : Fin 17) (hj:j.val < 14) :
    Represents (lhsRef i j.val) ((leftAdj i ᵥ* A) j) := by
  rw [strictSumNative i j hj]
  exact lhsRepNative i j.val

private theorem qSem (i : Nat) (j : Fin 17) (hj:j.val < 14) :
    Represents (qRef i j.val) (q i j) := by
  simp only [q,oldRead,if_pos hj,qRef,qRaw]
  exact immediate _

private theorem thetaSem (j : Fin 17) (hj:j.val < 14) : Represents (thRef j.val) (theta j) := by
  simp only [theta,oldRead,if_pos hj,thRef,thRaw]
  exact immediate _

private theorem sigmaSem (j : Fin 17) (hj:j.val < 14) : Represents (sgRef j.val) (sigma j) := by
  simp only [sigma,oldRead,if_pos hj,sgRef,sgRaw]
  exact immediate _

private theorem lambdaSem (j : Fin 17) (hj:j.val < 14)
    (hc:clock j=v (donorNode[j.val]!)) : Represents (lamRef j.val) (lambda j) := by
  rw [lambda,hc]
  exact mul_rep (thetaSem j hj) (subRep (immediate _) (immediate _))

private theorem extraSem (j : Fin 17) (hj:j.val < 14) :
    Represents (q4Extra j.val) ((leftAdj 4 ᵥ* A) j-q 4 j+q 4 13*theta j) := by
  exact add_rep (subRep (leftSem 4 j hj) (qSem 4 j hj))
    (mul_rep (qSem 4 13 (by decide)) (thetaSem j hj))

private theorem sigmaU_nonzero : sigma 12≠0 := by
  have h : v 731=sigma 12 := (sigmaSem 12 (by decide)) _ schurGuard.1
  rw [←h]
  exact nz_sound schurGuard.2.2.1

private theorem lambdaT_nonzero : lambda 11≠0 := by
  have h : v 779=lambda 11 := (lambdaSem 11 (by decide) actualT) _ schurGuard.2.1
  rw [←h]
  exact nz_sound schurGuard.2.2.2

private theorem thetaV : theta 13=1 := by
  have h : v oneAddr=theta 13 := (thetaSem 13 (by decide)) _
    (by simpa [thRef] using congrArg some finalMask.1)
  rw [←h]
  exact one_V

private theorem sigmaT : sigma 11=0 := by
  have h : v zeroAddr=sigma 11 := (sigmaSem 11 (by decide)) _
    (by simpa [sgRef] using congrArg some finalMask.2.1)
  rw [←h]
  exact zero_V

private theorem sigmaV : sigma 13=0 := by
  have h : v zeroAddr=sigma 13 := (sigmaSem 13 (by decide)) _
    (by simpa [sgRef] using congrArg some finalMask.2.2)
  rw [←h]
  exact zero_V

private theorem lambdaU : lambda 12=0 := by simp [lambda,c12]
private theorem lambdaV : lambda 13=0 := by simp [lambda,c13]

theorem lowerU3 : (leftAdj 3 ᵥ* A) 12=rightAdj 3 12 := by
  have e : cbRaw 1=(leftAdj 3 ᵥ* A) 12/sigma 12 :=
    (divRep (leftSem 3 12 (by decide)) (sigmaSem 12 (by decide))) _ schurRaw.1
  rw [show rightAdj 3 12=cbRaw 1*sigma 12 by simp [rightAdj,lambdaU]]
  rw [e]
  field_simp [sigmaU_nonzero]

theorem lowerU4 : (leftAdj 4 ᵥ* A) 12=rightAdj 4 12 := by
  have e : cbRaw 3=((leftAdj 4 ᵥ* A) 12-q 4 12+q 4 13*theta 12)/sigma 12 :=
    (divRep (extraSem 12 (by decide)) (sigmaSem 12 (by decide))) _ schurRaw.2.1
  rw [show rightAdj 4 12=q 4 12-q 4 13*theta 12+cbRaw 3*sigma 12 by simp [rightAdj,lambdaU]]
  rw [e]
  field_simp [sigmaU_nonzero] <;> ring

theorem lowerT3 : (leftAdj 3 ᵥ* A) 11=rightAdj 3 11 := by
  have e : cbRaw 0=(leftAdj 3 ᵥ* A) 11/lambda 11 :=
    (divRep (leftSem 3 11 (by decide)) (lambdaSem 11 (by decide) actualT)) _ schurRaw.2.2.1
  rw [show rightAdj 3 11=cbRaw 0*lambda 11 by simp [rightAdj,sigmaT]]
  rw [e]
  field_simp [lambdaT_nonzero]

theorem lowerT4 : (leftAdj 4 ᵥ* A) 11=rightAdj 4 11 := by
  have e : cbRaw 2=((leftAdj 4 ᵥ* A) 11-q 4 11+q 4 13*theta 11)/lambda 11 :=
    (divRep (extraSem 11 (by decide)) (lambdaSem 11 (by decide) actualT)) _ schurRaw.2.2.2
  rw [show rightAdj 4 11=q 4 11-q 4 13*theta 11+cbRaw 2*lambda 11 by simp [rightAdj,sigmaT]]
  rw [e]
  field_simp [lambdaT_nonzero] <;> ring

theorem finalDonor (i : Nat) : (leftAdj i ᵥ* A) 13=rightAdj i 13 := by
  rw [strictSumNative i 13 (by decide)]
  simp [rightAdj,thetaV,sigmaV,lambdaV]

private theorem unsetDonor (i : Nat) (j : Fin 17) (hj:14 ≤ j.val) :
    (leftAdj i ᵥ* A) j=rightAdj i j := by
  have hn : ¬(j.val < 14) := by omega
  have lf : (leftAdj i ᵥ* A) j=0 := by
    rw [Matrix.vecMul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < 14
    · have h : A k j=0 := strict (by change k.val ≤ j.val;omega)
      change leftAdj i k*A k j=0
      rw [h,mul_zero]
    · simp [leftAdj,oldRead,hk]
  have rt : rightAdj i j=0 := by
    simp [rightAdj,q,theta,sigma,lambda,oldRead,hn]
  rw [lf,rt]

/-- All five literal adjoints are fully verified on every column after
the first eight physical stages, including unsupported padded columns.
The actual first-eight rank is used only for the remaining lower block. -/
theorem literalSuffixAdjoints (i : Nat) (hi:i < 5) (j : Fin 17) (hj:8 ≤ j.val) :
    (leftAdj i ᵥ* A) j=rightAdj i j := by
  by_cases new : 14 ≤ j.val
  · exact unsetDonor i j new
  by_cases v13 : j=(13:Fin 17)
  · subst j
    exact finalDonor i
  have hj12 : j.val ≤ 12 := by
    by_contra! bad
    exact v13 (Fin.ext (by change j.val=13;omega))
  by_cases solved : i < 13-j.val
  · exact chronologicallySolved j hj hj12 i solved
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := directResidualJoins
  have smallCases :
      (i=1 ∧ j.val=12) ∨ (i=2 ∧ j.val=12) ∨ (i=2 ∧ j.val=11) ∨
      (i=3 ∧ j.val=10) ∨ (i=4 ∧ j.val=10) ∨ (i=4 ∧ j.val=9) ∨
      (i=3 ∧ j.val=12) ∨ (i=4 ∧ j.val=12) ∨ (i=3 ∧ j.val=11) ∨ (i=4 ∧ j.val=11) :=
    by omega
  rcases smallCases with ⟨e,z⟩|⟨e,z⟩|⟨e,z⟩|⟨e,z⟩|⟨e,z⟩|⟨e,z⟩|⟨e,z⟩|⟨e,z⟩|⟨e,z⟩|⟨e,z⟩
  · have a : j=(12:Fin 17) := Fin.ext z
    rw [e,a]
    exact r1
  · have a : j=(12:Fin 17) := Fin.ext z
    rw [e,a]
    exact r2
  · have a : j=(11:Fin 17) := Fin.ext z
    rw [e,a]
    exact r3
  · have a : j=(10:Fin 17) := Fin.ext z
    rw [e,a]
    exact r4
  · have a : j=(10:Fin 17) := Fin.ext z
    rw [e,a]
    exact r5
  · have a : j=(9:Fin 17) := Fin.ext z
    rw [e,a]
    exact r6
  · have a : j=(12:Fin 17) := Fin.ext z
    rw [e,a]
    exact lowerU3
  · have a : j=(12:Fin 17) := Fin.ext z
    rw [e,a]
    exact lowerU4
  · have a : j=(11:Fin 17) := Fin.ext z
    rw [e,a]
    exact lowerT3
  · have a : j=(11:Fin 17) := Fin.ext z
    rw [e,a]
    exact lowerT4

#print axioms literalSuffixAdjoints
end ERKPhysical.Donor
