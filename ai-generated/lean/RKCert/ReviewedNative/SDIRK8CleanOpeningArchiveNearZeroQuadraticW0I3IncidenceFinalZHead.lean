module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthThree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCorePolynomialSlope
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three actual leading Z terms after the second time division
are one shared scalar times the square of the opening mass.
The derivative of the common rear bracket remains uncomputed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)

private theorem i3_head_factor_coeff_one {K : Type*} [CommRing K] (A B : K[X]) (h : B.coeff 0=0) :
    (A*B).coeff 1=A.coeff 0*B.coeff 1 := by
  have z:=X_mul_divX_add B
  rw [h,map_zero,add_zero] at z
  calc
    _=(X*(A*B.divX)).coeff 1 := by rw [←mul_left_comm A X,z]
    _=(A*B.divX).coeff 0 := coeff_X_mul _ _
    _=_ := by
      change constantCoeff (A*B.divX)=_
      rw [map_mul]
      change A.coeff 0*(B.divX).coeff 0=_
      rw [coeff_divX]

variable {K : Type*} [Field K] [CharZero K]

def quadraticW0I3FinalHeadMass (a b : K) : Fin 3→K :=
  ![2,1,quadraticW0I3IncidenceOpeningQ 16 (0:K) (a+b) 0]

theorem actual_quadratic_I3_final_Z_head_shape (a b : K) (ha : a^2=2) (hb : b^2=3) :
    ∃ c : K, ∀ i : Fin 3,
      ((quadraticW0I3IncidencePolynomialRows a b i).z.divX).coeff 0=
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
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let w:=quadraticI3IncidenceForward o
  let m:=fun i=>(ordinaryPair B i).z
  let m':=quadraticW0I3FinalHeadMass a b
  let a0:=fun i=>B (firstMark i)
  let b0:=fun i=>B (secondMark i)
  let read:=fun j P=>quadraticTapeRead (X:K[X]) z (quadraticTapePrefix 16 (quadraticI3TapeDrop j P))
  let Lx:=read 2 quadraticW0I3MiddleLeftCheckedTape
  let Lz:=read 2 quadraticW0I3MiddleLeftMassCheckedTape
  let P:=read 1 quadraticW0I3RightMassCheckedTape
  let F:=read 1 quadraticW0I3RightDefectPremixFinalTape
  let r:=fun t i=>quadraticI3ExplicitCoreRow t d (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) w V
  let S:=fun i=>quadraticI3ExplicitZSlope (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) h
  let rear:=Q 0*h 1+(Q 2-3*Q 0)*(2*h 2)
  let A:=fun i=>72*(m i)^3*(a0 i).z*(b0 i).z*(Lz*P)*(2*h 2)
  let u:=2*h' 2
  let k:=6+b
  let D:=f Lz*f P
  let delta:=2*h' 0-(k-3)^2*u
  have fX : f (X:K[X])=0 := by simp [f]
  have fz : f z=a+b := by simp [f,z]
  have fd : f d=(quadraticW0Den:K) := by simp [f,d]
  have fQ : (fun j=>f (Q j))=Q' := by
    have e:=i3_opening_q_map f 16 X z
    rw [fX,fz] at e
    exact e
  have fV : (fun j=>f (V j))=V' := by
    funext j
    change f (quadraticTapeRead X z (quadraticTapePrefix 16 (quadraticW0PaidRemainders j)))=
      quadraticTapeRead 0 (a+b) (quadraticTapePrefix 16 (quadraticW0PaidRemainders j))
    rw [quadratic_tape_map,fX,fz]
  have fH : (fun j=>f (h j))=h' := by
    have e:=i3_explicit_cubic_map f d V
    rw [fd,fV] at e
    exact e
  have fQv (j : Fin 3) : f (Q j)=Q' j := congrFun fQ j
  have fHv (j : Fin 3) : f (h j)=h' j := congrFun fH j
  have q2 : Q' 2=k*Q' 0 := actual_quadratic_I3_q2_head_relation a b ha hb 15
  have hc : h' 1+(3+b)*u=0 := actual_quadratic_I3_centre_rear_head_relation a b ha hb 15
  have h1 : h' 1=(3-k)*(2*h' 2) := by
    change h' 1=(3-(6+b))*(2*h' 2)
    change h' 1+(3+b)*(2*h' 2)=0 at hc
    linear_combination hc
  have hrear : rear.coeff 0=0 := by
    change f rear=0
    simp only [rear,map_add,map_sub,map_mul,map_ofNat,fQv,fHv]
    change Q' 0*h' 1+(Q' 2-3*Q' 0)*(2*h' 2)=0
    rw [q2,h1]
    ring
  have rowmass (i : Fin 3) : (f (m i))^3*f (a0 i).z*f (b0 i).z=(m' i)^2*(2*Q' 0) := by
    fin_cases i
    · change (f 2)^3*f 1*f (Q 0)=2^2*(2*Q' 0)
      rw [map_ofNat,map_one,fQv]
      ring
    · change (f 1)^3*f 2*f (Q 0)=1^2*(2*Q' 0)
      rw [map_ofNat,map_one,fQv]
      ring
    · change (f (Q 0))^3*f 2*f 1=(Q' 0)^2*(2*Q' 0)
      rw [map_ofNat,map_one,fQv]
      ring
  have main0 (i : Fin 3) : (r 0 i).z=A i*rear := by
    change (quadraticI3ExplicitCoreRow 0 d (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) w V).z=_
    rw [quadratic_I3_explicit_core_Z_zero_face]
  have mainS (i : Fin 3) : f (S i)=
      528*(f (m i))^3*f (a0 i).z*f (b0 i).z*Q' 0*D*u*delta := by
    change f (quadraticI3ExplicitZSlope (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) h)=_
    rw [quadratic_I3_explicit_Z_slope_map,fH,fQv 0,fQv 2]
    rw [quadratic_I3_explicit_Z_centred_slope (f (m i)) (f (n i)) (Q' 0) (Q' 2)
      (f Lx) (f Lz) (f P) (f F) k (archiveMapPair f (a0 i)) (archiveMapPair f (b0 i)) h' q2 h1]
    rfl
  refine ⟨2*Q' 0*D*u*(72*rear.coeff 1+528*Q' 0*delta),?_⟩
  intro i
  rw [coeff_divX]
  change (r X i).z.coeff 1=(m' i)^2*_
  have z1 : (r X i).z.coeff 1=(r 0 i).z.coeff 1+(S i).coeff 0 :=
    quadratic_I3_explicit_Z_coeff_one d (m i) (n i) (Q 0) (Q 2) Lx Lz P F (a0 i) (b0 i) w V
  rw [z1,main0,i3_head_factor_coeff_one _ _ hrear]
  change f (A i)*rear.coeff 1+f (S i)=(m' i)^2*_
  rw [mainS]
  simp only [A,map_mul,map_pow,map_ofNat,fHv]
  change 72*(f (m i))^3*f (a0 i).z*f (b0 i).z*D*u*rear.coeff 1+
    528*(f (m i))^3*f (a0 i).z*f (b0 i).z*Q' 0*D*u*delta=(m' i)^2*_
  calc
    _=((f (m i))^3*f (a0 i).z*f (b0 i).z)*(D*u*(72*rear.coeff 1+528*Q' 0*delta)) := by ring
    _=_ := by rw [rowmass]; ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
