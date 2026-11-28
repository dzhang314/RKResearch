module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointStep
public import RKCert.ReviewedNative.ERK10FixedQ29AdicHostTail

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 520000
variable {R : Type*} [CommRing R]

theorem rawTransact_combine (K : Site→Site→R) (v w u : Site→R)
    (s t z : R) (i : Site) :
    rawTransact K (fun j=>s*v j+t*w j+z*u j) i=
      s*rawTransact K v i+t*rawTransact K w i+z*rawTransact K u i := by
  simp only [rawTransact,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadraticHostGap_as_power (c a b : R) (h2 : IsUnit (2:R)) :
    let p:=actualHost c a b
    quadraticHostGap c a b=forwardPowerGap c a b 2+
      (fun i=>-(2*p.r*(3:R)⁻¹ʳ)*forwardPowerGap c a b 1 i) := by
  let p:=actualHost c a b
  let v:=rawClock c a b
  let K:=actualK c a b
  let e:=2*p.r*(3:R)⁻¹ʳ
  have pE : (fun i=>p.eval2 (v i))=(fun i=>1*(v i)^2+(-e)*v i+0*v i) := by
    funext i
    unfold HostInput.eval2 e
    ring
  funext i
  change rawTransact K (fun j=>p.eval2 (v j)) i-p.int2 (v i)=_
  rw [pE,rawTransact_combine K (fun j=>(v j)^2) v v 1 (-e) 0]
  simp only [forwardPowerGap,Pi.add_apply,pow_one]
  norm_num
  unfold HostInput.int2 e
  linear_combination -(p.r*(3:R)⁻¹ʳ*(v i)^2)*(Ring.mul_inverse_cancel _ h2)

theorem cubicHostGap_as_power (c a b : R) :
    let p:=actualHost c a b
    cubicHostGap c a b=forwardPowerGap c a b 3+
      (fun i=>-(p.r+p.t)*forwardPowerGap c a b 2 i)+
      (fun i=>(p.r*p.t)*forwardPowerGap c a b 1 i) := by
  let p:=actualHost c a b
  let v:=rawClock c a b
  let K:=actualK c a b
  have pE : (fun i=>p.eval3 (v i))=
      (fun i=>1*(v i)^3+(-(p.r+p.t))*(v i)^2+(p.r*p.t)*v i) := by
    funext i
    unfold HostInput.eval3
    ring
  funext i
  change rawTransact K (fun j=>p.eval3 (v j)) i-p.int3 (v i)=_
  rw [pE,rawTransact_combine K (fun j=>(v j)^3) (fun j=>(v j)^2) v 1 (-(p.r+p.t)) (p.r*p.t)]
  simp only [forwardPowerGap,Pi.add_apply,pow_one]
  norm_num
  unfold HostInput.int3
  ring

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ] (c a b : R)
variable (hp : (decic R).eval c=0) (hc : ρ c=2) (ha : ρ a=11) (hb : ρ b=20)
variable (hRoot : (headQuadratic c).eval a=0) (hOther : b=headSum c-a)
include ρ hp hc ha hb hRoot hOther

/-- Both full-forward host residual laws, now proved from the *actual*
operator and ports, not required as assumptions of the low-edge induction. -/
theorem actual_forward_host_laws : ForwardHostLaws c a b := by
  let p:=actualHost c a b
  have h2 : IsUnit (2:R) := (standard_paid ρ).1
  have hS (i : ℕ) (hI : 1 ≤ i) (hL : i ≤ 3) : rawAnn c a b 4 (forwardPowerGap c a b i) :=
    actual_forwardPowerGap_ann ρ c a b hp hc ha hb hRoot hOther i 4
      (by omega) (by omega) (by omega)
  apply actual_host_laws_of_ann4 ρ c a b hp hc ha hb hRoot hOther
  · rw [quadraticHostGap_as_power c a b h2]
    exact rawAnn_add c a b (hS 2 (by omega) (by omega))
      (rawAnn_scale c a b (-(2*p.r*(3:R)⁻¹ʳ)) (hS 1 (by omega) (by omega)))
  · rw [cubicHostGap_as_power c a b]
    exact rawAnn_add c a b
      (rawAnn_add c a b (hS 3 (by omega) (by omega))
        (rawAnn_scale c a b (-(p.r+p.t)) (hS 2 (by omega) (by omega))))
      (rawAnn_scale c a b (p.r*p.t) (hS 1 (by omega) (by omega)))

theorem actual_low_edge (t : RKCert.Tree) (ht : t.order ≤ 3) (he : rawTreeErr c a b t=0) :
    rawTreeEdge c a b t=0 :=
  actual_low_edge_of_host_laws ρ c a b hp hc ha hb
    (actual_forward_host_laws ρ c a b hp hc ha hb hRoot hOther) t ht he

theorem actual_fourth_edge (t : RKCert.Tree) (ht : t.order=4) (he : rawTreeErr c a b t=0) :
    rawLine c a b (rawTreeEdge c a b t) :=
  actual_fourth_edge_of_host_laws ρ c a b hp hc ha hb
    (actual_forward_host_laws ρ c a b hp hc ha hb hRoot hOther) t ht he

end Actual
end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_forward_host_laws
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_low_edge
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_fourth_edge
