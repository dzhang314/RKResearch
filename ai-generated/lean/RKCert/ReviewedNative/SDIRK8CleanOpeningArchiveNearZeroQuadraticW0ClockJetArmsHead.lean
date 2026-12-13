module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceForwardHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The physical constant head of each of the two clock-jet arms
vanishes. This fixes the sign at the original normalized columns
without constructing or evaluating any positive-time coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open ArchiveQ0 (a2)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns
  (jScale wScale constantLine normalized_at_zero)

private theorem clock_jet_opening_head_coefficients {R : Type*} [CommRing R] (a : R) (ha : a^2=2) :
    (12+8*a)*jScale (1+a)=(7+5*a)*wScale (1+a) := by
  have j : jScale (1+a)=-4*(a-1) := by unfold jScale; ring
  have w : wScale (1+a)=-16*(a-1)^2 := by
    unfold wScale a2
    rw [show (1:R)+a-1=a by ring,ha,show (1:R)+a-2=a-1 by ring]
    ring
  have h₁ : (12+8*a)*(-4*(a-1))=-16*(1+a) := by
    linear_combination (-32:R)*ha
  have h₂ : (7+5*a)*(-16*(a-1)^2)=-16*(1+a) := by
    linear_combination (48-80*a)*ha
  rw [j,w,h₁,h₂]

theorem quadratic_w0_clock_jet_opening_head_mix {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let z:=a+b
    let Q:=quadraticW0I3IncidenceOpeningQ 21 (0:K) z
    let s:=(12+4*(z^3-9*z))*Q 0
    let r:=2*Q 1-(4-(z^3-9*z))*Q 0
    s*jScale (1+a)=r*wScale (1+a) := by
  let z:=a+b
  let Q:=quadraticW0I3IncidenceOpeningQ 21 (0:K) z
  have o : z^3-9*z=2*a := by
    dsimp only [z]
    linear_combination (a+3*b)*ha+(3*a+b)*hb
  have hQ : 2*Q 1=(11+3*a)*Q 0 := actual_quadratic_I3_q1_head_relation a b ha hb 20
  have sH : (12+4*(z^3-9*z))*Q 0=(12+8*a)*Q 0 := by rw [o]; ring
  have rH : 2*Q 1-(4-(z^3-9*z))*Q 0=(7+5*a)*Q 0 := by rw [hQ,o]; ring
  change ((12+4*(z^3-9*z))*Q 0)*jScale (1+a)=
    (2*Q 1-(4-(z^3-9*z))*Q 0)*wScale (1+a)
  rw [sH,rH]
  calc
    _=((12+8*a)*jScale (1+a))*Q 0 := by ring
    _=((7+5*a)*wScale (1+a))*Q 0 := by rw [clock_jet_opening_head_coefficients a ha]
    _=_ := by ring

private theorem clock_jet_normalized_arms_head_zero {R : Type*} [CommRing R]
    (s r d u v : R) (h : s*jScale u=r*wScale u) :
    let c:=normalized (0:R) u v
    s*((2*d)*(c 0).a)+r*((2*d)*(c 1).a)=0 ∧
      s*((2*d^6)*(c 2).a)+r*((2*d^6)*(c 3).a)=0 := by
  let c:=normalized (0:R) u v
  let l:=(constantLine : Segre.Col R).a
  have a₀ : (c 0).a=jScale u*jScale v*l :=
    congrArg (fun x : Segre.Col R=>x.a) (normalized_at_zero u v 0)
  have a₁ : (c 1).a=(-(wScale u*jScale v))*l :=
    congrArg (fun x : Segre.Col R=>x.a) (normalized_at_zero u v 1)
  have a₂ : (c 2).a=(-(jScale u*wScale v))*l :=
    congrArg (fun x : Segre.Col R=>x.a) (normalized_at_zero u v 2)
  have a₃ : (c 3).a=wScale u*wScale v*l :=
    congrArg (fun x : Segre.Col R=>x.a) (normalized_at_zero u v 3)
  change s*((2*d)*(c 0).a)+r*((2*d)*(c 1).a)=0 ∧
    s*((2*d^6)*(c 2).a)+r*((2*d^6)*(c 3).a)=0
  rw [a₀,a₁,a₂,a₃]
  constructor
  · linear_combination (2*d*jScale v*l)*h
  · linear_combination (-(2*d^6*wScale v*l))*h

theorem actual_quadratic_W0_clock_normalized_arms_head_zero {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (d v : K) :
    let z:=a+b
    let Q:=quadraticW0I3IncidenceOpeningQ 21 (0:K) z
    let s:=(12+4*(z^3-9*z))*Q 0
    let r:=2*Q 1-(4-(z^3-9*z))*Q 0
    let c:=normalized (0:K) (1+a) v
    s*((2*d)*(c 0).a)+r*((2*d)*(c 1).a)=0 ∧
      s*((2*d^6)*(c 2).a)+r*((2*d^6)*(c 3).a)=0 := by
  dsimp only
  exact clock_jet_normalized_arms_head_zero _ _ d (1+a) v
    (quadratic_w0_clock_jet_opening_head_mix a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
