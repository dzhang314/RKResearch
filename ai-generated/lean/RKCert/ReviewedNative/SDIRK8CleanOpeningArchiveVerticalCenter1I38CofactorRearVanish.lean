module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawQOrderTwo
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPrincipalPower
import all RKCert.ReviewedNative.PolynomialFourColumnGuard
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The omitted gate kills the projected front wedge modulo the
square of the puncture. The only cancellation in that quotient
uses the named live rear cofactor, and the only polynomial
cancellation removes two already-proved formal powers. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open Moment.PrincipalPower
open VerticalCenter2Model (rawGate)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (cofactors shift_sq)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem i38_col_eq_zero (p : Segre.Col R) (ha : p.a=0) (hb : p.b=0) (hc : p.c=0) :
    p=⟨0,0,0⟩ := by
  cases p
  simp_all

theorem i38_signed_cofactor_annihilates (C : Fin 4→Segre.Col R) :
    let r:=cofactors C
    add (scale (r 0) (C 0)) (add (scale (r 1) (C 1))
      (add (scale (r 2) (C 2)) (scale (r 3) (C 3))))=⟨0,0,0⟩ := by
  apply i38_col_eq_zero <;> simp [cofactors,Segre.det,add,scale] <;> ring

private theorem i38_unit_times_zero (d c : R) (live : IsUnit d) (z : d*c=0) : c=0 := by
  obtain ⟨w,inv⟩:=isUnit_iff_exists_inv'.mp live
  calc
    _=(w*d)*c := by rw [inv,one_mul]
    _=w*(d*c) := by rw [mul_assoc]
    _=_ := by rw [z,mul_zero]

theorem i38_front_projected_zero_of_cofactors (g u v : R) (s : Fin 4→R)
    (r₀ : archiveRawNormalizedR g u v 0=0) (r₁ : archiveRawNormalizedR g u v 1=0)
    (gate : s 0*archiveRawNormalizedR g u v 3-s 1*archiveRawNormalizedR g u v 2=0)
    (live : IsUnit (archiveRawNormalizedR g u v 2)) :
    Y g (reducedFrontWedge g u s) (W g v)=⟨0,0,0⟩ := by
  let A:=Y g (J g u) (W g v)
  let B:=Y g (W g u) (W g v)
  let r:=archiveRawNormalizedR g u v
  have h:=i38_signed_cofactor_annihilates (normalized g u v)
  change add (scale (r 0) (normalized g u v 0)) (add (scale (r 1) (normalized g u v 1))
    (add (scale (r 2) (normalized g u v 2)) (scale (r 3) (normalized g u v 3))))=⟨0,0,0⟩ at h
  have z₀ : r 0=0 := r₀
  have z₁ : r 1=0 := r₁
  rw [z₀,z₁] at h
  have ha : r 2*(-1*A.a)+r 3*B.a=0 := by
    simpa [normalized,A,B,add,scale] using congrArg Segre.Col.a h
  have hb : r 2*(-1*A.b)+r 3*B.b=0 := by
    simpa [normalized,A,B,add,scale] using congrArg Segre.Col.b h
  have hc : r 2*(-1*A.c)+r 3*B.c=0 := by
    simpa [normalized,A,B,add,scale] using congrArg Segre.Col.c h
  have e : s 0*r 3-s 1*r 2=0 := gate
  have eq : Y g (reducedFrontWedge g u s) (W g v)=subColumn (scale (s 0) A) (scale (s 1) B) := by
    rw [reducedFrontWedge,Y_sub_left,Y_scale_left,Y_scale_left]
  rw [eq]
  apply i38_col_eq_zero
  · change s 0*A.a-s 1*B.a=0
    apply i38_unit_times_zero (r 2) _ live
    linear_combination -(s 0)*ha+B.a*e
  · change s 0*A.b-s 1*B.b=0
    apply i38_unit_times_zero (r 2) _ live
    linear_combination -(s 0)*hb+B.b*e
  · change s 0*A.c-s 1*B.c=0
    apply i38_unit_times_zero (r 2) _ live
    linear_combination -(s 0)*hc+B.c*e

noncomputable def i38ShiftedRawR (G U V : R[X]) (i : Fin 4) : R[X] :=
  (archiveRawNormalizedR G U V i).divX.divX

theorem i38_shifted_raw_gate_dvd [IsDomain R] (G U V : R[X])
    (h₀ : (X:R[X])^2∣archiveRawNormalizedR G U V 0)
    (h₁ : (X:R[X])^2∣archiveRawNormalizedR G U V 1)
    (gate : (X:R[X])^5∣rawGate G U V) :
    (X:R[X])^3∣i38ShiftedRawR G U V 0*archiveRawNormalizedR G U V 3-
      i38ShiftedRawR G U V 1*archiveRawNormalizedR G U V 2 := by
  let r:=archiveRawNormalizedR G U V
  let s:=i38ShiftedRawR G U V
  have r₀ : r 0=(X:R[X])^2*s 0 := shift_sq _ h₀
  have r₁ : r 1=(X:R[X])^2*s 1 := shift_sq _ h₁
  have z : rawGate G U V=(X:R[X])^2*(s 0*r 3-s 1*r 2) := by
    change r 0*r 3-r 1*r 2=_
    rw [r₀,r₁]
    ring
  rw [z] at gate
  exact dvd_power_cancel X_ne_zero 2 3 gate

theorem i38_raw_front_wedge_vanishes_in_short_quotient [IsDomain R]
    (f : R[X]→+*S) (square : (f (X:R[X]))^2=0) (G U V : R[X])
    (h₀ : (X:R[X])^2∣archiveRawNormalizedR G U V 0)
    (h₁ : (X:R[X])^2∣archiveRawNormalizedR G U V 1)
    (gate : (X:R[X])^5∣rawGate G U V)
    (live : IsUnit (archiveRawNormalizedR (f G) (f U) (f V) 2)) :
    Y (f G) (reducedFrontWedge (f G) (f U) (fun i=>f (i38ShiftedRawR G U V i)))
      (W (f G) (f V))=⟨0,0,0⟩ := by
  let R₀:=archiveRawNormalizedR G U V
  let R₁:=archiveRawNormalizedR (f G) (f U) (f V)
  let s:=i38ShiftedRawR G U V
  have img (i : Fin 4) : f (R₀ i)=R₁ i := archive_raw_normalized_R_map f G U V i
  have z₀ : R₁ 0=0 := by
    rw [←img 0,show R₀ 0=(X:R[X])^2*s 0 from shift_sq _ h₀,map_mul,map_pow,square,zero_mul]
  have z₁ : R₁ 1=0 := by
    rw [←img 1,show R₀ 1=(X:R[X])^2*s 1 from shift_sq _ h₁,map_mul,map_pow,square,zero_mul]
  obtain ⟨q,hq⟩:=i38_shifted_raw_gate_dvd G U V h₀ h₁ gate
  change s 0*R₀ 3-s 1*R₀ 2=(X:R[X])^3*q at hq
  have nil : (f (X:R[X]))^3=0 := by
    rw [show (3:ℕ)=2+1 from rfl,pow_add,square,zero_mul]
  have e:=congrArg f hq
  simp only [map_sub,map_mul,map_pow,img,nil,zero_mul] at e
  exact i38_front_projected_zero_of_cofactors (f G) (f U) (f V) (fun i=>f (s i)) z₀ z₁ e live

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
