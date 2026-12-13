module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceRearOneLiteralRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceCentreRear
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first live rear coefficient is the just-checked opening
read after applying the genuine two-slot paid power fits. The
centred discriminant is identically zero, without any tape check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open VerticalHistorical (i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff i38_jet_mk_zero_iff)

def quadraticI3RearH {R : Type*} [CommRing R] (v : R) : R :=
  -4*v^3+10*v^2-4*v

def quadraticI3RearU {R : Type*} [CommRing R] (v : R) : R :=
  2*v^3-8*v^2+10*v-4

private theorem i3_rear_hu_formula {R : Type*} [CommRing R] (v : R) :
    archiveSignedCoefficients v 1=quadraticI3RearH v ∧
      2*archiveSignedCoefficients v 2=quadraticI3RearU v := by
  constructor <;> simp [archiveSignedCoefficients,archiveFeed,archiveBeta,
    quadraticI3RearH,quadraticI3RearU] <;> ring

variable {K : Type*} [Field K] [CharZero K]

private theorem i3_rear_scalar_heads (b : K) (hb : b^2=3) :
    let c:=(3+b)/2
    quadraticI3RearH c=-3-2*b ∧ quadraticI3RearU c=(1+b)/2 ∧
      archiveSignedCoefficients c 0=(15+9*b)/2 := by
  refine ⟨?_,?_,?_⟩
  · dsimp only [quadraticI3RearH]
    linear_combination (-2-b/2)*hb
  · dsimp only [quadraticI3RearU]
    linear_combination ((1+b)/4)*hb
  · simp [archiveSignedCoefficients,archiveFeed,archiveBeta]
    linear_combination ((7+b)/4)*hb

theorem actual_quadratic_I3_centre_delta_zero (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    let h:=quadraticI3GradedRearCubic (quadraticW0Den:K)
      (quadraticW0I3IncidencePowerRead (n+1) (0:K) (a+b))
    2*h 0-(3+b)^2*(2*h 2)=0 := by
  let d : K:=quadraticW0Den
  let v:=(3+b)/2
  let V:=quadraticW0I3IncidencePowerRead (n+1) (0:K) (a+b)
  let h:=quadraticI3GradedRearCubic d V
  obtain ⟨h0,_,h2⟩:=quadratic_I3_graded_cubic_read d v V
    (actual_quadratic_I3_centre_power_head a b ha hb n)
  have hu : 2*archiveSignedCoefficients v 2=(1+b)/2 := by
    rw [(i3_rear_hu_formula v).2]
    exact (i3_rear_scalar_heads b hb).2.1
  have hA : archiveSignedCoefficients v 0=(15+9*b)/2 :=
    (i3_rear_scalar_heads b hb).2.2
  have e : (3+b)^2*((1+b)/2)=15+9*b := by
    linear_combination ((7+b)/2)*hb
  change 2*h 0-(3+b)^2*(2*h 2)=0
  change h 0 = _ at h0
  change h 2 = _ at h2
  rw [h0,h2,hA]
  calc
    _=d^3*((15+9*b)-(3+b)^2*(2*archiveSignedCoefficients v 2)) := by ring
    _=0 := by rw [hu,e,sub_self,mul_zero]

noncomputable def quadraticW0I3LiveRear (a b : K) : K[X] :=
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (X:K[X]) (C (a+b))
  let V:=quadraticW0I3IncidencePowerRead 16 (X:K[X]) (C (a+b))
  let h:=quadraticI3GradedRearCubic (C (quadraticW0Den:K)) V
  Q 0*h 1+(Q 2-3*Q 0)*(2*h 2)

omit [CharZero K] in
private theorem i3_rear_coeff_one_mul (F G : K[X]) :
    (F*G).coeff 1=F.coeff 1*G.coeff 0+F.coeff 0*G.coeff 1 := by
  rw [mul_coeff_one]
  exact add_comm _ _

private theorem i3_rear_live_hu (a b : K) (hb : b^2=3) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let A:=quadraticI3RearH v+C (3+b)*quadraticI3RearU v
    A.coeff 0=0 ∧ A.coeff 1=(5-b)*(quadraticLiteralJet a b).coeff 0 ∧
      (quadraticI3RearU v).coeff 0=(1+b)/2 := by
  let J:=quadraticLiteralJet a b
  let v:=quadraticJetCentre b J
  let A:=quadraticI3RearH v+C (3+b)*quadraticI3RearU v
  let c:=(3+b)/2
  have v0 : v.coeff 0=c := by simp [v,quadraticJetCentre,c]
  have v1 : v.coeff 1=J.coeff 0 := by
    change (C c+X*J).coeff 1=J.coeff 0
    rw [coeff_add,coeff_C_succ,coeff_X_mul,zero_add]
  let f : K[X]→+*K:=constantCoeff
  have fu : f (quadraticI3RearU v)=(1+b)/2 := by
    simp only [quadraticI3RearU,map_add,map_sub,map_mul,map_pow,map_ofNat]
    change quadraticI3RearU (v.coeff 0)=_
    rw [v0]
    exact (i3_rear_scalar_heads b hb).2.1
  have fh : f (quadraticI3RearH v)=-3-2*b := by
    simp only [quadraticI3RearH,map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
    change quadraticI3RearH (v.coeff 0)=_
    rw [v0]
    exact (i3_rear_scalar_heads b hb).1
  have A0 : f A=0 := by
    dsimp only [A]
    have cf : f (C (3+b))=3+b := coeff_C_zero
    rw [map_add,map_mul,cf,fu,fh]
    linear_combination (1/2:K)*hb
  have v2 : (v^2).coeff 1=2*c*J.coeff 0 := by
    rw [pow_two,i3_rear_coeff_one_mul,v0,v1]
    ring
  have v20 : (v^2).coeff 0=c^2 := by
    change f (v^2)=_
    rw [map_pow]
    change (v.coeff 0)^2=_
    rw [v0]
  have v3 : (v^3).coeff 1=3*c^2*J.coeff 0 := by
    rw [show (3:ℕ)=2+1 by rfl,pow_succ,i3_rear_coeff_one_mul,v2,v20,v0,v1]
    ring
  have h1 : (quadraticI3RearH v).coeff 1=(-12*c^2+20*c-4)*J.coeff 0 := by
    unfold quadraticI3RearH
    simp only [coeff_add,coeff_sub,neg_mul,coeff_neg,coeff_ofNat_mul,v2,v3,v1]
    ring
  have u1 : (quadraticI3RearU v).coeff 1=(6*c^2-16*c+10)*J.coeff 0 := by
    unfold quadraticI3RearU
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_ofNat_succ,v2,v3,v1]
    ring
  have ar : -12*c^2+20*c-4+(3+b)*(6*c^2-16*c+10)=5-b := by
    dsimp only [c]
    linear_combination ((5+3*b)/2)*hb
  change f A=0 ∧ A.coeff 1=(5-b)*J.coeff 0 ∧ f (quadraticI3RearU v)=(1+b)/2
  refine ⟨A0,?_,fu⟩
  change (quadraticI3RearH v+C (3+b)*quadraticI3RearU v).coeff 1=_
  rw [coeff_add,coeff_C_mul,h1,u1]
  calc
    _=(-12*c^2+20*c-4+(3+b)*(6*c^2-16*c+10))*J.coeff 0 := by ring
    _=_ := by rw [ar]

private theorem i3_rear_live_plain (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let Q:=quadraticW0I3IncidenceOpeningQ 16 (X:K[X]) (C (a+b))
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let F:=Q 0*quadraticI3RearH v+(Q 2-3*Q 0)*quadraticI3RearU v
    (X:K[X])^2∣F := by
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (X:K[X]) (C (a+b))
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let A:=quadraticI3RearH v+C (3+b)*quadraticI3RearU v
  let B:=Q 2-C (6+b)*Q 0
  let F:=Q 0*quadraticI3RearH v+(Q 2-3*Q 0)*quadraticI3RearU v
  let f : K[X]→+*K:=constantCoeff
  let q:=quadraticW0I3IncidenceOpeningQ 16 (0:K) (a+b)
  have eq : (fun i=>f (Q i))=q := by
    have e:=i3_opening_q_map f 16 (X:K[X]) (C (a+b))
    rw [show f (X:K[X])=0 by simp [f],show f (C (a+b))=a+b by simp [f]] at e
    exact e
  have B0 : B.coeff 0=0 := by
    change f B=0
    have cf : f (C (6+b))=6+b := coeff_C_zero
    simp only [B,map_sub,map_mul,cf,congrFun eq 2,congrFun eq 0]
    change q 2-(6+b)*q 0=0
    have e : q 2=(6+b)*q 0:=actual_quadratic_I3_q2_head_relation a b ha hb 15
    rw [e,sub_self]
  obtain ⟨hA0,hA1,hU0⟩:=i3_rear_live_hu a b hb
  have e : F=Q 0*A+B*quadraticI3RearU v := by
    simp only [F,A,B,map_add,map_ofNat]
    ring
  have t : F.coeff 1=0 := by
    rw [e,coeff_add,i3_rear_coeff_one_mul,i3_rear_coeff_one_mul]
    change A.coeff 0=0 at hA0
    change A.coeff 1=_ at hA1
    change (quadraticI3RearU v).coeff 0=(1+b)/2 at hU0
    rw [hA0,hA1,hU0,B0,mul_zero,zero_mul,zero_add,add_zero]
    change (Q 0).coeff 0*((5-b)*(quadraticLiteralJet a b).coeff 0)+
      (Q 2-C (6+b)*Q 0).coeff 1*((1+b)/2)=0
    rw [coeff_sub,coeff_C_mul]
    have hr:=actual_quadratic_I3_rear_one_linear a b ha hb
    change (Q 0).coeff 0*(5-b)*(quadraticLiteralJet a b).coeff 0+
      ((1+b)/2)*((Q 2).coeff 1-(6+b)*(Q 0).coeff 1)=0 at hr
    linear_combination hr
  have z : F.coeff 0=0 := by
    change A.coeff 0=0 at hA0
    rw [e,coeff_add,mul_coeff_zero,mul_coeff_zero,hA0,B0,mul_zero,zero_mul,add_zero]
  change (X:K[X])^2∣F
  apply X_pow_dvd_iff.mpr
  intro j hj
  have e : j=0 ∨ j=1 := by omega
  rcases e with rfl | rfl
  · exact z
  · exact t

theorem actual_quadratic_I3_rear_dvd_two (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (X:K[X])^2∣quadraticW0I3LiveRear a b := by
  let m:=i38JetMk K 1
  let d:=C (quadraticW0Den:K)
  let z:=C (a+b)
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (X:K[X]) z
  let V:=quadraticW0I3IncidencePowerRead 16 (X:K[X]) z
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let h:=quadraticI3GradedRearCubic d V
  let W:=quadraticW0I3IncidencePowerRead 2 (m X) (m z)
  let F:=Q 0*quadraticI3RearH v+(Q 2-3*Q 0)*quadraticI3RearU v
  have ht : (m (X:K[X]))^16=0 := by
    rw [←map_pow]
    apply (i38_jet_mk_zero_iff (n:=1) _).mpr
    exact pow_dvd_pow (X:K[X]) (by decide)
  have eV (i : Fin 6) : m (V i)=W i := by
    let p:=quadraticW0PaidRemainders i
    change m (quadraticTapeRead X z (quadraticTapePrefix 16 p))=
      quadraticTapeRead (m X) (m z) (quadraticTapePrefix 2 p)
    rw [quadratic_tape_map]
    exact (quadratic_tape_prefix_read_of_nil (m X) (m z) 16 p ht).trans
      (quadratic_tape_prefix_read_of_nil (m X) (m z) 2 p (i38_jet_mk_nil (K:=K) 1)).symm
  have fit : QuadraticSharedPowerFit (m d) (m v) (fun i=>m (V i)) := by
    rw [funext eV]
    exact actual_quadratic_W0_I3_incidence_power_fit 1 (by decide) a b ha hb
  let hv:=quadraticI3GradedRearCubic (m d) (fun i=>m (V i))
  have eh (i : Fin 3) : m (h i)=hv i := congrFun (i3_explicit_cubic_map m d V) i
  obtain ⟨_,e1,e2⟩:=quadratic_I3_graded_cubic_read (m d) (m v) (fun i=>m (V i)) fit
  have h1 : m (h 1)=(m d)^3*quadraticI3RearH (m v) := by
    rw [eh]
    exact e1.trans (congrArg (fun x=>(m d)^3*x) (i3_rear_hu_formula (m v)).1)
  have u : m (2*h 2)=(m d)^3*quadraticI3RearU (m v) := by
    rw [map_mul,map_ofNat,eh]
    change 2*hv 2=_
    rw [show hv 2=(m d)^3*archiveSignedCoefficients (m v) 2 from e2]
    calc
      _=(m d)^3*(2*archiveSignedCoefficients (m v) 2) := by ring
      _=_ := by rw [(i3_rear_hu_formula (m v)).2]
  have mH : m (quadraticI3RearH v)=quadraticI3RearH (m v) := by
    simp only [quadraticI3RearH,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  have mU : m (quadraticI3RearU v)=quadraticI3RearU (m v) := by
    simp only [quadraticI3RearU,map_add,map_sub,map_mul,map_pow,map_ofNat]
  have ee : m (quadraticW0I3LiveRear a b)=m (d^3*F) := by
    change m (Q 0*h 1+(Q 2-3*Q 0)*(2*h 2))=m (d^3*F)
    calc
      _=m (Q 0)*m (h 1)+m (Q 2-3*Q 0)*m (2*h 2) := by
        rw [map_add,map_mul,map_mul]
      _=_ := by
        rw [h1,u]
        simp only [F,map_add,map_mul,map_pow,mH,mU]
        ring
  have hf : m F=0 :=
    (i38_jet_mk_zero_iff (n:=1) _).mpr (i3_rear_live_plain a b ha hb)
  apply (i38_jet_mk_zero_iff (n:=1) _).mp
  change m (quadraticW0I3LiveRear a b)=0
  rw [ee,map_mul,hf,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
