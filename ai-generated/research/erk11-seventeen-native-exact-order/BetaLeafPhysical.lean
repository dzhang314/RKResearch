module

public import NativeOriginalWindow14

public import BetaCloneBary
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset Donor
open scoped Matrix

noncomputable def kappaXβ : ℝ := nodalAtFresh 0/thetaScale
noncomputable def kappaYβ : ℝ := nodalAtFresh 1/nodalAtFresh 0
noncomputable def gammaXβ (m : Nat) : ℝ := leafFactorβ 1 m/nodalAtFresh 0
noncomputable def gammaYβ (m : Nat) : ℝ := leafFactorβ 2 m/nodalAtFresh 1

theorem deltaXClock (f : Fin 17→ℝ) :
    deltaβ 0 ⬝ᵥ (fun i=>clock i*f i)=xFresh 0*(deltaβ 0 ⬝ᵥ f)+kappaXβ*(theta ⬝ᵥ f) := by
  have h : theta ⬝ᵥ f=thetaScale*compactBaryβ 0 f := literalThetaBarycentric f
  rw [literalDeltaClock 0 f,h]
  unfold kappaXβ
  change xFresh 0*(deltaβ 0 ⬝ᵥ f)+nodalAtFresh 0*compactBaryβ 0 f=
    xFresh 0*(deltaβ 0 ⬝ᵥ f)+(nodalAtFresh 0/thetaScale)*(thetaScale*compactBaryβ 0 f)
  field_simp [thetaScaleNZ]

theorem deltaYClock (f : Fin 17→ℝ) :
    deltaβ 1 ⬝ᵥ (fun i=>clock i*f i)=xFresh 1*(deltaβ 1 ⬝ᵥ f)+kappaYβ*(deltaβ 0 ⬝ᵥ f) := by
  rw [literalDeltaClock 1 f,literalDeltaBarycentric 0 f]
  unfold kappaYβ
  change xFresh 1*(deltaβ 1 ⬝ᵥ f)+nodalAtFresh 1*compactBaryβ 1 f=
    xFresh 1*(deltaβ 1 ⬝ᵥ f)+(nodalAtFresh 1/nodalAtFresh 0)*(nodalAtFresh 0*compactBaryβ 1 f)
  field_simp [nodalAtFresh_ne]

theorem xQLeaf (m : Nat) (hm:1≤m) (h2:m≤2) (f : Fin 17→ℝ) :
    qβ 1 m ⬝ᵥ (fun j=>clock j*f j) =
      (qβ 1 m ⬝ᵥ f)-((m+1:Nat):ℝ)*(qβ 1 (m+1) ⬝ᵥ f)-gammaXβ m*(deltaβ 0 ⬝ᵥ f) :=
  weightedLeafScaled 1 m hm (by omega) (by change m+1≤3;omega) f (deltaβ 0) (nodalAtFresh 0)
    (nodalAtFresh_ne 0) (literalDeltaBarycentric 0 f)

theorem yQLeaf (f : Fin 17→ℝ) :
    qβ 2 1 ⬝ᵥ (fun j=>clock j*f j) =
      (qβ 2 1 ⬝ᵥ f)-(2:ℝ)*(qβ 2 2 ⬝ᵥ f)-gammaYβ 1*(deltaβ 1 ⬝ᵥ f) := by
  have h := weightedLeafScaled 2 1 (by decide) (by decide) (by decide) f (deltaβ 1) (nodalAtFresh 1)
    (nodalAtFresh_ne 1) (literalDeltaBarycentric 1 f)
  norm_num at h ⊢
  exact h

#print axioms deltaXClock
#print axioms yQLeaf
end ERKPhysical.BetaTables

