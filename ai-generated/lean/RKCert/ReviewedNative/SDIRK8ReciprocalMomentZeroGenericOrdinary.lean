module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericClockDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroOrdinaryResidue
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual generic zero-center incidence is impossible. The
ordinary minor is carried into the principal-power quotient,
the earned unit row factors cancel there, and a single x factor
gives the incompatible first-cofactor ratio. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4 PrincipalPower ZeroGuards

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro h
  rw [h,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {K : Type*} [Field K] [CharZero K]

theorem zero_generic_ordinary_deck_impossible (T : ValuationSubring K)
    (x U V W t Q a L : T) (d : Fin 6→T)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orientation : IsLocalRing.residue T U=559)
    (clean : U^2=1+2*U) (front : a*(2+6*U)=2-4*U) (na : IsLocalRing.residue T a≠0)
    (vfit : V=x*W) (tval : (t:K)=zeroT (x:K) (V:K)) (qval : (Q:K)=zeroQ (x:K) (V:K))
    (t0 : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (q0 : IsLocalRing.residue T Q=IsLocalRing.residue T W)
    (root : genericG (IsLocalRing.residue T W*(IsLocalRing.residue T W+1))=0)
    (lfit : planeR (IsLocalRing.residue T W)*IsLocalRing.residue T L=
      IsLocalRing.residue T a*planeP (IsLocalRing.residue T W))
    (d0 : d 0=1+U) (d1 : d 1=1+2*U) (d2 : d 2=1-x*L)
    (d3 : IsLocalRing.residue T (d 3)=1)
    (d4 : IsLocalRing.residue T (d 4)≠0) (d5 : IsLocalRing.residue T (d 5)≠0)
    (plus : IsLocalRing.residue T (d 5)+3≠0)
    (van : ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(d j:K))=0) : False := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0:=small
  have ori : ρ U=559:=orientation
  let h:=zeroHead t Q
  let A:=fun j : Fin 6=>ρ (d j)
  have center : ρ V=0:=by rw [vfit,map_mul,small,zero_mul]
  have n1bar : ρ (V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by simpa [ρ,center,map_ofNat] using neg_ne_zero.mpr (residue_two_ne hp)
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have n2 : (V:K)-2≠0:=coe_ne_zero_of_residue_ne T (V-2) n2bar
  have hm : h.map T.subtype=zeroHead (t:K) (Q:K):=by
    apply Head4.eq_fields
    all_goals simp [h,zeroHead,Head4.map]
  let k:=(2*headP2 (V:K)*(x:K)^2)⁻¹
  have norm : scaleHead k (signedHead (x:K) (V:K))=h.map T.subtype:=by
    rw [hm,show k=(2*headP2 (V:K)*(x:K)^2)⁻¹ from rfl,
      normalize_zero_head (x:K) (V:K) nx n1 n2,←tval,←qval]
  have zT : ordinaryHeadMinor x U V d h=0:=by
    apply (show Function.Injective T.subtype from fun _ _ e=>Subtype.ext e)
    rw [ordinaryHeadMinor_map,←norm,ordinaryHeadMinor_scale]
    change k^3*ordinaryHeadMinor (x:K) (U:K) (V:K) (fun j=>(d j:K)) (signedHead (x:K) (V:K))=0
    rw [ordinaryHeadMinor_signed,van,mul_zero]
  have mass : (h.map ρ).eval 0≠0:=by
    have hm0 : h.map ρ=⟨ρ t,ρ W,1,0⟩:=by
      apply Head4.eq_fields
      all_goals simp [h,zeroHead,Head4.map] <;> exact q0
    rw [hm0]
    exact zero_generic_head_mass_ne (ρ t) (ρ W) hp t0 root
  have a0 : A 0=560:=by
    change ρ (d 0)=560
    norm_num [d0,ori,map_ofNat]
  have a1 : A 1=1119:=by
    change ρ (d 1)=1119
    norm_num [d1,ori,map_ofNat]
  have a2 : A 2=1:=by
    change ρ (d 2)=1
    rw [d2,map_sub,map_one,map_mul,sx,zero_mul,sub_zero]
  have allLive (i : Fin 6) : A i≠0:=by
    fin_cases i
    · change A 0≠0
      rw [a0]
      exact value_live hp _ 753 409 (by norm_num)
    · change A 1≠0
      rw [a1]
      exact value_live hp _ 949 1030 (by norm_num)
    · change A 2≠0
      rw [a2]
      exact one_ne_zero
    · change ρ (d 3)≠0
      rw [d3]
      exact one_ne_zero
    · exact d4
    · exact d5
  have p3 : 3+A 5≠0:=by
    rw [add_comm]
    exact plus
  let B:=fun i : Fin 3=>ordinaryHeadBE x V d h i
  have BL (i : Fin 3) : ρ (B i)≠0:=by
    change ρ (ordinaryHeadBE x V d h i)≠0
    rw [ordinaryHeadBE_map,small,center]
    exact zero_ordinary_BE_live A (h.map ρ) i hp allLive mass p3
  let f:=jetMap x 2
  have nil : (f x)^2=0:=jet_power_zero x 2
  have vJ : f V=f x*f W:=by rw [vfit,map_mul]
  have bUnit (i : Fin 3) : IsUnit (f (B i)):=(residue_ne_isUnit T (B i) (BL i)).map f
  have row (i : Fin 3) :
      (ordinaryHeadRow x U V d h i).map f=
        Vec3.scale (f (B i)) (zeroGenericRow (f x) (f U) (f W) (f (d (ordinarySite i)))) := by
    have bm : f (B i)=ordinaryHeadBE (f x) (f V) (fun j=>f (d j)) (h.map f) i:=
      ordinaryHeadBE_map f x V d h i
    rw [ordinaryHeadRow_map,bm,vJ]
    unfold ordinaryHeadRow ordinaryHeadBE
    exact zero_generic_row_jet (f x) (f U) (f W) (f (d (ordinarySite i))) _ _ nil
  have jz:=congrArg f zT
  change f (det3 (ordinaryHeadRow x U V d h 0) (ordinaryHeadRow x U V d h 1)
    (ordinaryHeadRow x U V d h 2))=f 0 at jz
  rw [map_det3,map_zero,row 0,row 1,row 2,det3_scale_rows] at jz
  have dz : det3 (zeroGenericRow (f x) (f U) (f W) (f (d 0)))
      (zeroGenericRow (f x) (f U) (f W) (f (d 1)))
      (zeroGenericRow (f x) (f U) (f W) (f (d 2)))=0:=by
    apply (((bUnit 0).mul (bUnit 1)).mul (bUnit 2)).mul_right_inj.mp
    have os0 : ordinarySite (0:Fin 3)=(0:Fin 6):=by decide
    have os1 : ordinarySite (1:Fin 3)=(1:Fin 6):=by decide
    have os2 : ordinarySite (2:Fin 3)=(2:Fin 6):=by decide
    simpa only [os0,os1,os2,mul_zero] using jz
  have p0 : f (d 0)=1+f U:=by rw [d0,map_add,map_one]
  have p1 : f (d 1)=1+2*f U:=by rw [d1,map_add,map_mul,map_one,map_ofNat]
  have p2 : f (d 2)=1-f x*f L:=by rw [d2,map_sub,map_mul,map_one]
  rw [p0,p1,p2,zero_generic_det_eps] at dz
  let eps : T:=2+4*U
  have e0 : ρ eps=2238:=by norm_num [eps,ori,map_ofNat]
  have epsLive : ρ eps≠0:=by rw [e0];exact value_live hp _ 990 2149 (by norm_num)
  have epsU : IsUnit (2+4*f U):=by
    simpa only [eps,map_add,map_mul,map_ofNat] using (residue_ne_isUnit T eps epsLive).map f
  have du : det3 (zeroGenericUnitRow (f x) (f U) (f W) (1+f U))
      (zeroGenericUnitRow (f x) (f U) (f W) (1+2*f U))
      (zeroGenericUnitRow (f x) (f U) (f W) (1-f x*f L))=0:=by
    apply (epsU.pow 2).mul_right_inj.mp
    simpa only [mul_zero] using dz
  have cleanJ : (f U)^2=1+2*f U:=by
    simpa only [map_add,map_mul,map_pow,map_one,map_ofNat] using congrArg f clean
  have e:=zero_generic_det_jet (f x) (f U) (f W) (f L) nil cleanJ
  rw [du,mul_zero] at e
  let P:=(2+6*U)*L+(2-4*U)*(1+W)
  have pm : f P=(2+6*f U)*f L+(2-4*f U)*(1+f W):=by
    simp only [P,map_add,map_mul,map_sub,map_one,map_ofNat]
  rw [←pm] at e
  let c : T:=1680+4056*U
  have c0 : ρ c=2268984:=by norm_num [c,ori,map_ofNat]
  have cLive : ρ c≠0:=by rw [c0];exact value_live hp _ 96 211273 (by norm_num)
  have cU : IsUnit (1680+4056*f U):=by
    simpa only [c,map_add,map_mul,map_ofNat] using (residue_ne_isUnit T c cLive).map f
  have xP : f (x*P)=0:=by
    apply cU.mul_right_inj.mp
    simp only [map_mul,mul_zero]
    linear_combination -e
  have near : Near x 2 (x*P) 0:=by
    apply (near_iff_jet x 2 _ _).2
    rw [map_zero]
    exact xP
  obtain ⟨b,hb⟩:=near
  have nxT : x≠0:=by intro z;exact nx (by rw [z];rfl)
  have Peq : P=x*b:=by
    apply mul_left_cancel₀ nxT
    linear_combination hb
  have P0:=congrArg ρ Peq
  simp only [P,map_add,map_mul,map_sub,map_one,map_ofNat,sx,zero_mul] at P0
  have front0:=congrArg ρ front
  simp only [map_add,map_mul,map_sub,map_ofNat] at front0
  have frontLive : 2+6*ρ U≠0:=by
    rw [orientation]
    exact value_live hp _ 933 3037 (by norm_num)
  have physical : ρ L= -(ρ a)*(1+ρ W):=by
    apply mul_left_cancel₀ frontLive
    linear_combination P0+(1+ρ W)*front0
  exact zero_generic_incidence_ratio_impossible (ρ a) (ρ W) (ρ L) hp na root lfit physical

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
