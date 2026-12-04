module

public import RKCert.ReviewedNative.SDIRK8FullFourthDegree
public import RKCert.ReviewedNative.SDIRK8FourthPrimitivePhysical
public import RKCert.ReviewedNative.SDIRK8FrontClockPencil
public import RKCert.ReviewedNative.QuadraticClockNorm

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.FullFourth
open Polynomial Donor.Primitive CubicReads Interpolation RegularClock.FrontClock RegularClock
variable {R : Type*} [CommRing R]

noncomputable def norm (g u v : R) : R :=
  let r:=integralRows g u v 0;let t:=integralRows g u v 1
  QuadraticClockNorm.norm (constant r t) (linear g r t) (square g r t) (raw g u v)

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

theorem original_sextic (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0) :
    (raw g (F.t/g) (F.u/g)).eval (nodes A (F.spine.node 3)/g)=0 := by
  let i:=F.spine.node 3
  let u:=F.t/g;let v:=F.u/g;let x:=nodes A i/g
  have gx : g*x=nodes A i:=by dsimp [x];field_simp
  have sft : x-1=CubicReads.shift A g i/g:=by
    change nodes A i/g-1=(nodes A i-g*1)/g
    field_simp
  have df:=((Donor.Primitive.original_front F o lo ng hd).1).defect
  have localLaw : den u (x-1)*normalizedDefect A g i=num u (x-1) := by
    rw [sft]
    change den u _*(D2 A i/g^2)=_
    rw [mul_div_assoc',mul_comm (den u _)]
    apply (div_eq_iff (pow_ne_zero 2 ng)).mpr
    simpa only [mul_one,one_mul,mul_comm] using df
  have stage:=Uncancelled.physical_quartic F o lo ng hd dirty i
  have paid:=Uncancelled.eliminate_stage _ _ _ _ _ _ _ _ _ stage localLaw
  rw [raw_eval]
  change Uncancelled.q₁ g u v*(mass g u*MidpointFour.gauss (g*x)*den u (x-1)^2-
      num u (x-1)*den u (x-1)*polynomial (coefP false g u) (g*x))+
    Uncancelled.q₂ g u v*num u (x-1)*(polynomial (coefD false g u) (g*x)*den u (x-1)-mass g u*num u (x-1))=0
  rw [gx];exact paid

/-- No equal-opening, rank or fourth-slope assumption is needed for this
uncancelled necessary condition; the shared quartic uses the all-dirty chart. -/
theorem original_norm (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0) :
    norm g (F.t/g) (F.u/g)=0 :=
  QuadraticClockNorm.norm_zero (RegularClock.FrontClock.original F o lo ng hd) _ (raw_degree ..)
    (original_sextic F o lo ng hd dirty)

end RKResearch.Certified.Graded.DepthNine.Legendre.FullFourth
