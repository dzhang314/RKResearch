module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveBrackets
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The archived four-row matrix inherits the actual incidence minors
under literal homogeneous clock and fifth-pair equalities. The transfer
does not cancel any archived coordinate, row scale, or nodal difference. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut DelayedRatio CubicReads

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def archiveOpeningIndex (i : Fin 4) : Fin 6 := ⟨i.val,by have h:=i.isLt;omega⟩

def archivedTapNumerator (F : Frame A b g) (pairs : Fin 6→Pair K) (rho : Pair K) (i : Fin 4) :=
  let a:=forwardCoefficients (F.t/g)
  let p:=pairs (archiveOpeningIndex i)
  if i=3 then archiveFifthNumerator a p.x (g*p.z) (pairs 2).x (g*(pairs 2).z) rho.x rho.z
  else archiveForwardP a p.x (g*p.z)

def archivedTapMultiplier (F : Frame A b g) (pairs : Fin 6→Pair K) (rho : Pair K) (i : Fin 4) :=
  let e:=archiveForwardEpsilon (forwardCoefficients (F.t/g))
  if i=3 then e*(g*(pairs 2).z)*rho.x else e

def archivedIncidenceRow (F : Frame A b g) (pairs : Fin 6→Pair K) (rho : Pair K) (i : Fin 4) :
    Fin 3→K :=
  let p:=pairs (archiveOpeningIndex i)
  let q:=g*p.z
  let y:=p.z-p.x
  let v:=F.u/g
  let e:=archivedNodalE F pairs i
  let f:=archivedNodalO F pairs i
  let be:=archivedBE v q y e f
  let ze:=archivedZE v q y e f
  ![archivedTapNumerator F pairs rho i*be,
    archivedTapMultiplier F pairs rho i*q*ze,
    archivedTapMultiplier F pairs rho i*y*ze]

def archivedTapScale (g : K) (pairs : Fin 6→Pair K) (h : K) (i : Fin 4) :=
  if i=3 then (g*(pairs 2).z)*h else 1

def archivedIncidenceScale (F : Frame A b g) (pairs : Fin 6→Pair K) (h : K) (i : Fin 4) :=
  36*beta (F.u/g)*(g*(pairs (archiveOpeningIndex i)).z)^4*
    archivedTapScale g pairs h i*archivedNodalScale F pairs i

theorem actual_archive_tap_scale (F : Frame A b g) (ng : g≠0) (pairs : Fin 6→Pair K)
    (rho : Pair K) (h : K) (i : Fin 4)
    (valid : ∀ j,(pairs j).x=(pairs j).z*nodes A (stageDeck F 6 (by decide) j))
    (num : rho.x=h*fifthNumerator F) (den : rho.z=h*fifthDenominator F) :
    let q:=g*(pairs (archiveOpeningIndex i)).z
    let r:=archivedTapScale g pairs h i
    archivedTapNumerator F pairs rho i=6*q^3*r*ordinaryTapNumerator F i ∧
    archivedTapMultiplier F pairs rho i=6*r*ordinaryTapMultiplier F i := by
  let p:=pairs (archiveOpeningIndex i)
  let m:=pairs 2
  let q:=g*p.z
  let ad:=g*m.z
  let C:=F.spine.node (firstFourSite i)
  let C3:=F.spine.node 3
  let x:=ordinaryClock A g C
  let a3:=ordinaryClock A g C3
  let a:=forwardCoefficients (F.t/g)
  have atI : p.x=q*x := by
    rw [show p.x=p.z*nodes A C from valid (archiveOpeningIndex i)]
    change p.z*nodes A C=(g*p.z)*(nodes A C/g)
    field_simp [ng]
  have at3 : m.x=ad*a3 := by
    rw [show m.x=m.z*nodes A C3 from valid 2]
    change m.z*nodes A C3=(g*m.z)*(nodes A C3/g)
    field_simp [ng]
  have eps : archiveForwardEpsilon a=6*forwardEpsilon (F.t/g):=
    archive_forward_epsilon (F.t/g)
  by_cases fourth : i=3
  · have P:=archive_fifth_homogeneous a p.x q m.x ad rho.x rho.z x a3 atI at3
    constructor
    · simp only [archivedTapNumerator, archivedTapScale, ordinaryTapNumerator, ite_eq_left fourth]
      change archiveFifthNumerator a p.x q m.x ad rho.x rho.z=
        6*q^3*(ad*h)*(fifthNumerator F*integratedStrictMark a x-
          fifthDenominator F*(x-a3)*quadraticMark a x)
      rw [P,num,den]
      ring
    · simp only [archivedTapMultiplier, archivedTapScale, ordinaryTapMultiplier, ite_eq_left fourth]
      change archiveForwardEpsilon a*ad*rho.x=
        6*(ad*h)*(fifthNumerator F*forwardEpsilon (F.t/g))
      rw [eps,num]
      ring
  · have P:=(archive_forward_homogeneous a p.x q x atI).2
    constructor
    · simp only [archivedTapNumerator, archivedTapScale, ordinaryTapNumerator, ite_eq_right fourth]
      change archiveForwardP a p.x q=6*q^3*1*integratedStrictMark a x
      rw [mul_one,P]
    · simp only [archivedTapMultiplier, archivedTapScale, ordinaryTapMultiplier, ite_eq_right fourth,
        mul_one]
      exact eps

theorem actual_archive_incidence_row_scale (F : Frame A b g) (ng : g≠0)
    (pairs : Fin 6→Pair K) (rho : Pair K) (h : K) (i : Fin 4) (k : Fin 3)
    (valid : ∀ j,(pairs j).x=(pairs j).z*nodes A (stageDeck F 6 (by decide) j))
    (live : beta (F.u/g)≠0) (num : rho.x=h*fifthNumerator F) (den : rho.z=h*fifthDenominator F) :
    g^3*archivedIncidenceRow F pairs rho i k=archivedIncidenceScale F pairs h i*
      scalarIncidenceRow F i k := by
  let p:=pairs (archiveOpeningIndex i)
  let q:=g*p.z
  let y:=p.z-p.x
  let C:=F.spine.node (firstFourSite i)
  let Y:=oppositeClock A g C
  let v:=F.u/g
  let sN:=ordinaryTapNumerator F i
  let sW:=ordinaryTapMultiplier F i
  let aN:=archivedTapNumerator F pairs rho i
  let aW:=archivedTapMultiplier F pairs rho i
  let r:=archivedTapScale g pairs h i
  let σ:=archivedNodalScale F pairs i
  let M:=archivedIncidenceScale F pairs h i
  let be:=archivedBE v q y (archivedNodalE F pairs i) (archivedNodalO F pairs i)
  let ze:=archivedZE v q y (archivedNodalE F pairs i) (archivedNodalO F pairs i)
  let E:=scalarAcceleratorRead F i
  let O:=scalarFollowerRead F i
  let L:=feed v*O-signedCorrection v Y*E
  let R:=quadraticMark (signedCoefficients v) Y*O-integratedStrictMark (signedCoefficients v) Y*E
  obtain ⟨N,W⟩:=actual_archive_tap_scale F ng pairs rho h i valid num den
  change aN=6*q^3*r*sN at N
  change aW=6*r*sW at W
  obtain ⟨B,Z⟩:=actual_archive_rear_brackets F ng pairs i valid live
  change g^3*be=(6*beta v*q*σ)*L at B
  change g^3*ze=(6*beta v*q^3*σ)*R at Z
  have scale : M=36*beta v*q^4*r*σ:=rfl
  have y_eq : y=q*Y := by
    change p.z-p.x=q*Y
    rw [show p.x=p.z*nodes A C from valid (archiveOpeningIndex i)]
    change p.z-p.z*nodes A C=(g*p.z)*((1-nodes A C)/g)
    field_simp [ng]
  fin_cases k
  · change g^3*(aN*be)=M*(sN*L)
    calc
      _=aN*(g^3*be):=by ring
      _=_:=by rw [N,B,scale];ring
  · change g^3*(aW*q*ze)=M*(sW*R)
    calc
      _=aW*q*(g^3*ze):=by ring
      _=_:=by rw [W,Z,scale];ring
  · change g^3*(aW*y*ze)=M*(Y*(sW*R))
    calc
      _=aW*y*(g^3*ze):=by ring
      _=_:=by rw [W,Z,y_eq,scale];ring

theorem incidenceDet_row_scale {R : Type*} [CommRing R] (w : Fin 3→R) (M : Fin 3→Fin 3→R) :
    incidenceDet (fun i j=>w i*M i j)=(w 0*w 1*w 2)*incidenceDet M := by
  unfold incidenceDet
  ring

theorem actual_archive_four_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) (pairs : Fin 6→Pair K) (rho : Pair K) (h : K)
    (valid : ∀ j,(pairs j).x=(pairs j).z*nodes A (stageDeck F 6 (by decide) j))
    (num : rho.x=h*fifthNumerator F) (den : rho.z=h*fifthDenominator F)
    (pick : Fin 3→Fin 4) :
    incidenceDet (fun r k=>archivedIncidenceRow F pairs rho (pick r) k)=0 := by
  let P : Fin 3→Fin 3→K:=fun r=>archivedIncidenceRow F pairs rho (pick r)
  let S : Fin 3→Fin 3→K:=fun r=>scalarIncidenceRow F (pick r)
  let w : Fin 3→K:=fun r=>archivedIncidenceScale F pairs h (pick r)
  have cells : (fun r k=>g^3*P r k)=(fun r k=>w r*S r k) :=
    funext (fun r=>funext (fun k=>actual_archive_incidence_row_scale F ng pairs rho h
      (pick r) k valid opposite num den))
  have zero : incidenceDet S=0:=actual_scalar_four_minors F o lo ng hd clean sourceOnly opposite pick
  have eq := (incidenceDet_row_scale (fun _=>g^3) P).symm.trans
    ((congrArg incidenceDet cells).trans (incidenceDet_row_scale w S))
  change (g^3*g^3*g^3)*incidenceDet P=(w 0*w 1*w 2)*incidenceDet S at eq
  rw [zero,mul_zero] at eq
  have g3 : g^3≠0:=pow_ne_zero 3 ng
  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (mul_ne_zero g3 g3) g3)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
