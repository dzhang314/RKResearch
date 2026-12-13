module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceRearOneTransport
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalZHead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first positive time coefficient of the actual final core.
The checked rear condition and centred discriminant each kill
one summand of the existing Z coefficient-one formula. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_I3_final_Z_head_zero (a b : K) (ha : a^2=2) (hb : b^2=3) (i : Fin 3) :
    ((quadraticW0I3IncidencePolynomialRows a b i).z.divX).coeff 0=0 := by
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
  let n:=quadraticI3IncidenceOpeningNumerators o Q i
  let w:=quadraticI3IncidenceForward o
  let m:=(ordinaryPair B i).z
  let M:=B (firstMark i)
  let N:=B (secondMark i)
  let read:=fun j P=>quadraticTapeRead (X:K[X]) z (quadraticTapePrefix 16 (quadraticI3TapeDrop j P))
  let Lx:=read 2 quadraticW0I3MiddleLeftCheckedTape
  let Lz:=read 2 quadraticW0I3MiddleLeftMassCheckedTape
  let P:=read 1 quadraticW0I3RightMassCheckedTape
  let F:=read 1 quadraticW0I3RightDefectPremixFinalTape
  let r:=fun t=>quadraticI3ExplicitCoreRow t d m n (Q 0) (Q 2) Lx Lz P F M N w V
  let S:=quadraticI3ExplicitZSlope m n (Q 0) (Q 2) Lx Lz P F M N h
  have z0 : (r 0).z.coeff 1=0 := by
    have e : (r 0).z=(72*m^3*M.z*N.z*(Lz*P)*(2*h 2))*quadraticW0I3LiveRear a b := by
      change (quadraticI3ExplicitCoreRow 0 d m n (Q 0) (Q 2) Lx Lz P F M N w V).z=
        (72*m^3*M.z*N.z*(Lz*P)*(2*h 2))*(Q 0*h 1+(Q 2-3*Q 0)*(2*h 2))
      exact quadratic_I3_explicit_core_Z_zero_face d m n (Q 0) (Q 2) Lx Lz P F M N w V
    have dd : (X:K[X])^2∣(r 0).z := by
      rw [e]
      exact dvd_mul_of_dvd_right (actual_quadratic_I3_rear_dvd_two a b ha hb) _
    exact X_pow_dvd_iff.mp dd 1 (by decide)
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
  have H : h' 1=(3-(6+b))*(2*h' 2) := by
    have e : h' 1+(3+b)*(2*h' 2)=0 := actual_quadratic_I3_centre_rear_head_relation a b ha hb 15
    linear_combination e
  have D : 2*h' 0-(6+b-3)^2*(2*h' 2)=0 := by
    rw [show (6+b-3:K)=3+b by ring]
    exact actual_quadratic_I3_centre_delta_zero a b ha hb 15
  have ss : S.coeff 0=0 := by
    change f (quadraticI3ExplicitZSlope m n (Q 0) (Q 2) Lx Lz P F M N h)=0
    rw [quadratic_I3_explicit_Z_slope_map,fH,fQv 0,fQv 2]
    rw [quadratic_I3_explicit_Z_centred_slope (f m) (f n) (Q' 0) (Q' 2)
      (f Lx) (f Lz) (f P) (f F) (6+b) (archiveMapPair f M) (archiveMapPair f N) h' q2 H,
      D,mul_zero]
  rw [coeff_divX]
  change (r X).z.coeff 1=0
  have e : (r X).z.coeff 1=(r 0).z.coeff 1+S.coeff 0 :=
    quadratic_I3_explicit_Z_coeff_one d m n (Q 0) (Q 2) Lx Lz P F M N w V
  rw [e,z0,ss,add_zero]

noncomputable def quadraticW0I3IncidenceDeeperCore (a b : K) : K[X] :=
  let row:=quadraticW0I3IncidencePolynomialRows a b
  quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z.divX.divX)
    (quadraticW0I3IncidenceCoreWedge 16 (X:K[X]) (C (a+b)))

theorem actual_quadratic_I3_final_factor_two (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticW0I3IncidenceFinalCore a b=(X:K[X])^2*quadraticW0I3IncidenceDeeperCore a b := by
  let row:=quadraticW0I3IncidencePolynomialRows a b
  let W:=quadraticW0I3IncidenceCoreWedge 16 (X:K[X]) (C (a+b))
  have h (i : Fin 3) : (row i).z.divX=X*(row i).z.divX.divX := by
    have h0:=actual_quadratic_I3_final_Z_head_zero a b ha hb i
    have e:=X_mul_divX_add (row i).z.divX
    change ((row i).z.divX).coeff 0=0 at h0
    rw [h0,map_zero,add_zero] at e
    exact e.symm
  change quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z.divX) W=
    (X:K[X])^2*quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z.divX.divX) W
  rw [funext h]
  simp only [quadraticI3SignedShort]
  ring

theorem actual_quadratic_I3_final_core_one_zero (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (quadraticW0I3IncidenceFinalCore a b).coeff 1=0 := by
  have d : (X:K[X])^2∣quadraticW0I3IncidenceFinalCore a b :=
    ⟨quadraticW0I3IncidenceDeeperCore a b,actual_quadratic_I3_final_factor_two a b ha hb⟩
  exact X_pow_dvd_iff.mp d 1 (by decide)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
