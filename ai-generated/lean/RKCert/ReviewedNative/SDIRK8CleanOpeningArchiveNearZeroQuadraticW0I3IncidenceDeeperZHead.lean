module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalOneZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitLiveZSlopeSkew
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitZLiveCoefficientTwo
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The head after both physical Z divisions. Each of the three
live variation terms has the same mass-square row shape. Neither
an opening mass nor the common scalar is ever divided out. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem i3_z_product_two (P Q : K[X]) : (P*(X^2*Q)).coeff 2=P.coeff 0*Q.coeff 0 := by
  rw [show P*(X^2*Q)=(X:K[X])^2*(P*Q) by ring]
  calc
    _=(P*Q).coeff 0 := coeff_X_pow_mul _ 2 0
    _=_ := mul_coeff_zero _ _

theorem actual_quadratic_I3_deeper_Z_head_shape (a b : K) (ha : a^2=2) (hb : b^2=3) :
    ∃ c : K, ∀ i : Fin 3,
      ((quadraticW0I3IncidencePolynomialRows a b i).z.divX.divX).coeff 0=
        (quadraticW0I3FinalHeadMass a b i)^2*c := by
  let f : K[X]→+*K:=constantCoeff
  let z:=C (a+b)
  let d:=C (quadraticW0Den:K)
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (X:K[X]) z
  let V:=quadraticW0I3IncidencePowerRead 16 (X:K[X]) z
  let Q':=quadraticW0I3IncidenceOpeningQ 16 (0:K) (a+b)
  let V':=quadraticW0I3IncidencePowerRead 16 (0:K) (a+b)
  let h:=quadraticI3GradedRearCubic d V
  let h':=quadraticI3GradedRearCubic (quadraticW0Den:K) V'
  let B:=quadraticI3ExplicitCoreDeck o Q
  let m:=fun i=>(ordinaryPair B i).z
  let m':=quadraticW0I3FinalHeadMass a b
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let w:=quadraticI3IncidenceForward o
  let a0:=fun i=>B (firstMark i)
  let b0:=fun i=>B (secondMark i)
  let read:=fun j P=>quadraticTapeRead (X:K[X]) z (quadraticTapePrefix 16 (quadraticI3TapeDrop j P))
  let Lx:=read 2 quadraticW0I3MiddleLeftCheckedTape
  let Lz:=read 2 quadraticW0I3MiddleLeftMassCheckedTape
  let P:=read 1 quadraticW0I3RightMassCheckedTape
  let F:=read 1 quadraticW0I3RightDefectPremixFinalTape
  let r:=fun t i=>quadraticI3ExplicitCoreRow t d (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) w V
  let S:=fun i=>quadraticI3ExplicitZSlope (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) h
  let Z:=fun i=>quadraticI3FormalZ (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) h
  let D:=fun i=>(m i)^3*((a0 i).z*(b0 i).z)
  let k:=3+b
  let u:=h' 2
  let G:=quadraticI3CenterZCommon k u (Q' 0) (f Lx) (f Lz) (f P) (f F)
  let S0:=quadraticI3FlatZSlope (Q 0) (Q 2) Lx Lz P F h
  have fX : f (X:K[X])=0 := by simp [f]
  have fz : f z=a+b := by simp [f,z]
  have fd : f d=(quadraticW0Den:K) := by simp [f,d]
  have fQ : (fun j=>f (Q j))=Q' := by
    have e:=i3_opening_q_map f 16 X z
    rw [fX,fz] at e
    exact e
  have fQv (j : Fin 3) : f (Q j)=Q' j := congrFun fQ j
  have fV : (fun j=>f (V j))=V' := by
    funext j
    change f (quadraticTapeRead X z (quadraticTapePrefix 16 (quadraticW0PaidRemainders j)))=
      quadraticTapeRead 0 (a+b) (quadraticTapePrefix 16 (quadraticW0PaidRemainders j))
    rw [quadratic_tape_map,fX,fz]
  have fH : (fun j=>f (h j))=h' := by
    have e:=i3_explicit_cubic_map f d V
    rw [fd,fV] at e
    exact e
  have q2 : Q' 2=(6+b)*Q' 0 := actual_quadratic_I3_q2_head_relation a b ha hb 15
  have H : h' 1+k*(2*h' 2)=0 := actual_quadratic_I3_centre_rear_head_relation a b ha hb 15
  have Δ : 2*h' 0-k^2*(2*h' 2)=0 := actual_quadratic_I3_centre_delta_zero a b ha hb 15
  have hc : h'=quadraticI3CenterZCoeffs k u := by
    funext j
    fin_cases j
    · change h' 0=k^2*u
      change 2*h' 0-k^2*(2*u)=0 at Δ
      linear_combination (1/2:K)*Δ
    · change h' 1= -2*k*u
      change h' 1+k*(2*u)=0 at H
      linear_combination H
    · rfl
  have Szero : S0.coeff 0=0 := by
    change f (quadraticI3ExplicitZSlope 1 0 (Q 0) (Q 2) Lx Lz P F ⟨0,1⟩ ⟨0,1⟩ h)=0
    rw [quadratic_I3_explicit_Z_slope_map,fH,fQv 0,fQv 2]
    simp only [map_one,map_zero,archiveMapPair]
    have H0 : h' 1=(3-(6+b))*(2*h' 2) := by
      dsimp only [k] at H
      linear_combination H
    have d0 : 2*h' 0-(6+b-3)^2*(2*h' 2)=0 := by
      rw [show (6+b-3:K)=k by dsimp only [k]; ring]
      exact Δ
    rw [quadratic_I3_explicit_Z_centred_slope 1 0 (Q' 0) (Q' 2) (f Lx) (f Lz) (f P) (f F)
      (6+b) (⟨0,1⟩:Pair K) ⟨0,1⟩ h' q2 H0,d0,mul_zero]
  obtain ⟨A0,hA0⟩:=actual_quadratic_I3_rear_dvd_two a b ha hb
  let A:=72*(Lz*P)*(2*h 2)*A0
  have K0 (i : Fin 3) : (r 0 i).z.coeff 2=(D i).coeff 0*A.coeff 0 := by
    have e : (r 0 i).z=(72*(m i)^3*(a0 i).z*(b0 i).z*(Lz*P)*(2*h 2))*quadraticW0I3LiveRear a b := by
      change (quadraticI3ExplicitCoreRow 0 d (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) w V).z=
        (72*(m i)^3*(a0 i).z*(b0 i).z*(Lz*P)*(2*h 2))*(Q 0*h 1+(Q 2-3*Q 0)*(2*h 2))
      exact quadratic_I3_explicit_core_Z_zero_face d (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) w V
    have p : (r 0 i).z=D i*(X^2*A) := by
      rw [e,hA0]
      simp only [D,A]
      ring
    rw [p,i3_z_product_two]
  have K1 (i : Fin 3) : (S i).coeff 1=(D i).coeff 0*S0.coeff 1 := by
    let E:=144*(Lz*P)*(2*h 2)*A0*((m i)^3*((a0 i).x*(b0 i).z+(a0 i).z*(b0 i).x)+
      2*(m i)^2*(n i)*((a0 i).z*(b0 i).z))
    have e : S i=D i*S0-X^2*E := by
      change quadraticI3ExplicitZSlope (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) h=_
      rw [quadratic_I3_explicit_Z_slope_opening_skew]
      change D i*S0-144*(Lz*P)*(2*h 2)*quadraticW0I3LiveRear a b*
        ((m i)^3*((a0 i).x*(b0 i).z+(a0 i).z*(b0 i).x)+
          2*(m i)^2*(n i)*((a0 i).z*(b0 i).z))=_
      rw [hA0]
      simp only [E]
      ring
    have e0 : ((X:K[X])^2*E).coeff 1=0 := by
      have d : (X:K[X])^2∣(X:K[X])^2*E := ⟨E,rfl⟩
      exact X_pow_dvd_iff.mp d 1 (by decide)
    rw [e,coeff_sub,e0,sub_zero,mul_coeff_one,Szero,mul_zero,add_zero]
  have K2 (i : Fin 3) : ((Z i).coeff 2).coeff 0=(D i).coeff 0*G := by
    have q2' : Q' 2=(k+3)*Q' 0 := by
      rw [show (k+3:K)=6+b by dsimp only [k]; ring]
      exact q2
    have p : (Z i).map f=
        quadraticI3FormalZ (f (m i)) (f (n i)) (Q' 0) ((k+3)*Q' 0)
          (f Lx) (f Lz) (f P) (f F) (archiveMapPair f (a0 i)) (archiveMapPair f (b0 i))
            (quadraticI3CenterZCoeffs k u) := by
      change (quadraticI3FormalZ (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) h).map f=_
      rw [quadratic_I3_formal_Z_map,fQv 0,fQv 2,fH,q2',hc]
    change f ((Z i).coeff 2)=f (D i)*G
    rw [←coeff_map,p,quadratic_I3_formal_Z_center_coeff_two]
    simp only [D,G,archiveMapPair,map_pow,map_mul]
  have rowmass (i : Fin 3) : (f (m i))^3*f (a0 i).z*f (b0 i).z=(m' i)^2*(2*Q' 0) := by
    fin_cases i
    · change (f 2)^3*f 1*f (Q 0)=2^2*(2*Q' 0)
      rw [map_ofNat,map_one,fQv 0]
      ring
    · change (f 1)^3*f 2*f (Q 0)=1^2*(2*Q' 0)
      rw [map_ofNat,map_one,fQv 0]
      ring
    · change (f (Q 0))^3*f 2*f 1=(Q' 0)^2*(2*Q' 0)
      rw [map_ofNat,map_one,fQv 0]
      ring
  refine ⟨2*Q' 0*(A.coeff 0+S0.coeff 1+G),?_⟩
  intro i
  rw [coeff_divX,coeff_divX]
  change (r X i).z.coeff 2=(m' i)^2*_
  have e : (r X i).z.coeff 2=(r 0 i).z.coeff 2+(S i).coeff 1+((Z i).coeff 2).coeff 0 :=
    quadratic_I3_explicit_Z_coeff_two d (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) w V
  rw [e,K0,K1,K2]
  change f (D i)*A.coeff 0+f (D i)*S0.coeff 1+f (D i)*G=(m' i)^2*_
  simp only [D,map_mul,map_pow]
  calc
    _=((f (m i))^3*f (a0 i).z*f (b0 i).z)*(A.coeff 0+S0.coeff 1+G) := by ring
    _=_ := by rw [rowmass]; ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
