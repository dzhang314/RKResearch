module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneNonlinearClockDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneOrdinaryResidue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two nonlinear one-center roots contradict the ordinary
minor after a single integral signed-head normalization. Only the
literal original minor vanishing remains a field-level input. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

private theorem residue_value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro h
  rw [h,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {K : Type*} [Field K] [CharZero K]

theorem one_nonlinear_ordinary_deck_impossible (T : ValuationSubring K)
    (x U V W Q : T) (d : Fin 6→T)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=1)
    (wval : (W:K)=oneW (x:K) (V:K)) (qval : (Q:K)=oneQ (x:K) (V:K))
    (q0 : IsLocalRing.residue T Q=0) (root : (8*IsLocalRing.residue T W+4)^2=5)
    (r0 : IsLocalRing.residue T (d 0)=1+IsLocalRing.residue T U)
    (r1 : IsLocalRing.residue T (d 1)=1+2*IsLocalRing.residue T U)
    (r2 : IsLocalRing.residue T (d 2)=1) (r3 : IsLocalRing.residue T (d 3)=1)
    (r4 : IsLocalRing.residue T (d 4)=27+12*(8*IsLocalRing.residue T W+4))
    (r5 : IsLocalRing.residue T (d 5)=27+12*(8*IsLocalRing.residue T W+4))
    (van : ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(d j:K))=0) : False := by
  let ρ:=IsLocalRing.residue T
  let h:=oneHead W Q
  let a:=fun j : Fin 6=>ρ (d j)
  have nvbar : ρ V≠0:=by rw [center];exact one_ne_zero
  have ncbar : ρ (2*V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by norm_num [ρ,center,map_ofNat]
  have np1 : headP1 (V:K)≠0:=by
    unfold headP1
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num : (-2:K)≠0) (coe_ne_zero_of_residue_ne T V nvbar))
        (coe_ne_zero_of_residue_ne T (2*V-1) ncbar))
      (coe_ne_zero_of_residue_ne T (V-2) n2bar)
  have hm : h.map T.subtype=oneHead (W:K) (Q:K):=by
    apply Head4.eq_fields
    all_goals simp [h,oneHead,Head4.map]
  have norm : scaleHead (((x:K)*headP1 (V:K))⁻¹) (signedHead (x:K) (V:K))=h.map T.subtype:=by
    rw [hm,normalize_one_head (x:K) (V:K) nx np1,←wval,←qval]
  have z:=ordinary_head_normalization_zero T.subtype ρ (fun _ _ e=>Subtype.ext e)
    x U V d h (((x:K)*headP1 (V:K))⁻¹) norm van
  change ordinaryHeadMinor (ρ x) (ρ U) (ρ V) a (h.map ρ)=0 at z
  rw [small,center] at z
  have mass : (h.map ρ).eval 0≠0:=by
    have h0 : h.map ρ=⟨ρ W,1,0,0⟩:=by
      apply Head4.eq_fields
      all_goals simp [h,Head4.map,oneHead] <;> exact q0
    rw [h0]
    exact one_nonlinear_head_mass_ne (ρ W) hp root
  obtain ⟨_nz,_nd,lastLive,lastPlus⟩:=one_nonlinear_z_units (ρ W) hp root
  have first : a 0=1+ρ U:=r0
  have second : a 1=1+2*ρ U:=r1
  have third : a 2=1∨a 2=921:=Or.inl r2
  have plus : 2+a 5≠0:=by
    change 2+ρ (d 5)≠0
    rw [r5]
    have read : (2:IsLocalRing.ResidueField T)+(27+12*(8*ρ W+4))=29+12*(8*ρ W+4):=by ring
    rw [read]
    exact lastPlus
  have live (i : Fin 6) : a i≠0:=by
    fin_cases i
    · change a 0≠0
      exact residue_value_live hp _ 753 409 (by rw [first,orientation];norm_num)
    · change a 1≠0
      exact residue_value_live hp _ 949 1030 (by rw [second,orientation];norm_num)
    · change ρ (d 2)≠0
      rw [r2]
      exact one_ne_zero
    · change ρ (d 3)≠0
      rw [r3]
      exact one_ne_zero
    · change ρ (d 4)≠0
      rw [r4]
      exact lastLive
    · change ρ (d 5)≠0
      rw [r5]
      exact lastLive
  exact one_ordinary_head_deck_ne (ρ U) a (h.map ρ) hp orientation first second third plus live mass z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
