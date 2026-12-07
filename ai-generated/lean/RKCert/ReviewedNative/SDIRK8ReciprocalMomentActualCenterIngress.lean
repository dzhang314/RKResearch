module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentActualCharts
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentIntegralCenters
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentFrontValuation

@[expose] public section

/-! Direct physical valuation ingress from the supported two-level
read. The actual first openings, fourth clocks and two middle clocks
are unchanged; no integral clock tensor is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open GradedPathHeight ShiftedWords

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_realized_rear_family (F : Frame A b g) (o : HasOrder 8 A b) (ends : F.Ends)
    (x u v : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u)
    (clean : u^2=1+2*u) (front : 2+6*u≠0) :
    RealizedRearFamily x (frontA u) (frontB u)
      (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (physicalEdge F x)
      (fourthAlpha F x) (fourthDelta F x) v := by
  intro kr
  exact actual_normalized_moment_pencil F o ends x u v kr (scaleHead kr (signedHead x v))
    hx ht hv clean front rfl

/-- If the original strict diagonal lies outside the chosen valuation
ring, the actual opposite opening is integral and has residue
0,1,1/2, conditional on the independent exact guard v≠2. The
result retains the field-level realized family and normalized front
coefficients for all subsequent chart proofs. -/
theorem actual_reciprocal_center_ingress (F : Frame A b g) (o : HasOrder 8 A b)
    (ends : F.Ends) (ng : g≠0) (u v : K) (ht : g*u=F.t) (hv : g*v=F.u)
    (clean : u^2=1+2*u) (n2 : v-2≠0)
    (T : ValuationSubring K) (U : T) (uvalue : (U:K)=u)
    (orientation : IsLocalRing.residue T U=559)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (outside : g∉T) :
    ∃ x a b V : T,
      (x:K)=g⁻¹ ∧ (x:K)*g=1 ∧ IsLocalRing.residue T x=0 ∧
      (a:K)=frontA u ∧ (b:K)=frontB u ∧
      IsLocalRing.residue T a=360 ∧ IsLocalRing.residue T b=228 ∧
      IsLocalRing.residue T a≠0 ∧ (V:K)=v ∧
      (IsLocalRing.residue T V=0 ∨ IsLocalRing.residue T V=1 ∨ 2*IsLocalRing.residue T V=1) ∧
      RealizedRearFamily (x:K) (a:K) (b:K)
        (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (physicalEdge F (x:K))
        (fourthAlpha F (x:K)) (fourthDelta F (x:K)) v := by
  obtain ⟨x,xval,small⟩:=outside_reciprocal_small T g outside
  have hx : (x:K)*g=1:=by rw [xval,inv_mul_cancel₀ ng]
  have nx := reciprocal_ne_zero (x:K) g hx
  obtain ⟨a,b,ea,eb,ra,rb,na,_nb,nd⟩:=clean_front_integral_lift T U orientation hp
  rw [uvalue] at ea eb nd
  change (a:K)=frontA u at ea
  change (b:K)=frontB u at eb
  have p:=actual_realized_rear_family F o ends (x:K) u v hx ht hv clean nd
  rw [←ea,←eb] at p
  obtain ⟨V,Vval,centers⟩:=rear_family_integral_centers T x a b
    (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (physicalEdge F (x:K))
    (fourthAlpha F (x:K)) (fourthDelta F (x:K)) v p nx small na hp n2
  exact ⟨x,a,b,V,xval,hx,small,ea,eb,ra,rb,na,Vval,centers,p⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
