module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCofactorScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Symbolic scaling of the archive rows and their three-row minors.
The formulas are ring identities, including at a zero scale. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

def archiveRowGuardPower (i : Fin 4) : ℕ := ![4,4,8,10] i
def archiveMinorGuardPower (i : Fin 4) : ℕ := ![22,22,18,16] i

private def archiveTapGuardScale (h : R) (i : Fin 4) : R := if i=3 then h^2 else 1

private theorem archive_row_guard_power (h : R) (i : Fin 4) :
    h^4*(archiveCoordinateFactor h (archiveOpeningIndex i))^4*archiveTapGuardScale h i=
      h^(archiveRowGuardPower i) := by
  fin_cases i <;> norm_num [archiveRowGuardPower,archiveCoordinateFactor,
    archiveOpeningIndex,archiveTapGuardScale] <;> ring

private theorem forward_P_hom (a : Fin 3→R) (s n q : R) :
    archiveForwardP a (s*n) (s*q)=s^3*archiveForwardP a n q := by
  unfold archiveForwardP
  ring

private theorem forward_T_hom (a : Fin 3→R) (s n q : R) :
    archiveForwardT a (s*n) (s*q)=s^2*archiveForwardT a n q := by
  unfold archiveForwardT
  ring

private theorem forward_fifth_hom (a : Fin 3→R) (s h n q an ad tn td : R) :
    archiveFifthNumerator a (s*n) (s*q) (h*an) (h*ad) (h*tn) (h*td)=
      s^3*h^2*archiveFifthNumerator a n q an ad tn td := by
  unfold archiveFifthNumerator
  rw [forward_P_hom,forward_T_hom]
  ring

private theorem rear_BE_hom (v s h q y e f : R) :
    archivedBE v (s*q) (s*y) (h*e) (h*f)=(s*h)*archivedBE v q y e f := by
  unfold archivedBE archiveRearD
  ring

private theorem rear_ZE_hom (v s h q y e f : R) :
    archivedZE v (s*q) (s*y) (h*e) (h*f)=(s^3*h)*archivedZE v q y e f := by
  unfold archivedZE archiveRearT archiveRearP
  ring

private def archiveParameterTap (g : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) : Pair R :=
  let x:=p (archiveOpeningIndex i)
  let n:=x.x
  let q:=g*x.z
  let an:=(p 2).x
  let ad:=g*(p 2).z
  if i=3 then ⟨archiveFifthNumerator a n q an ad rho.x rho.z,ε*ad*rho.x⟩
  else ⟨archiveForwardP a n q,ε⟩

private def archiveParameterRear (g v : R) (p : Fin 6→Pair R) (i : Fin 4) : Pair R :=
  let x:=p (archiveOpeningIndex i)
  let q:=g*x.z
  let y:=x.z-x.x
  let e:=archiveParameterE g v p i
  let f:=archiveParameterO g v p i
  ⟨archivedBE v q y e f, archivedZE v q y e f⟩

private theorem archive_parameter_tap_guard (g h : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) :
    let T:=archiveParameterTap g a ε p rho i
    let T' :=archiveParameterTap g a ε (archiveRescaleDeck h p) (archiveScalePair h rho) i
    let s:=archiveCoordinateFactor h (archiveOpeningIndex i)
    let r:=archiveTapGuardScale h i
    T'.x=s^3*r*T.x ∧ T'.z=r*T.z := by
  let p':=archiveRescaleDeck h p
  let z:=archiveOpeningIndex i
  let s:=archiveCoordinateFactor h z
  have n : (p' z).x=s*(p z).x:=rfl
  have q : g*(p' z).z=s*(g*(p z).z) := by
    change g*(s*(p z).z)=_
    ring
  have an : (p' 2).x=h*(p 2).x:=rfl
  have ad : g*(p' 2).z=h*(g*(p 2).z) := by
    change g*(h*(p 2).z)=_
    ring
  have fold (x : Fin 6→Pair R) (r : Pair R) :
      archiveParameterTap g a ε x r i=
        if i=3 then ⟨archiveFifthNumerator a (x z).x (g*(x z).z) (x 2).x (g*(x 2).z) r.x r.z,
          ε*(g*(x 2).z)*r.x⟩
        else ⟨archiveForwardP a (x z).x (g*(x z).z),ε⟩:=rfl
  change (archiveParameterTap g a ε p' (archiveScalePair h rho) i).x=
      s^3*archiveTapGuardScale h i*(archiveParameterTap g a ε p rho i).x ∧
    (archiveParameterTap g a ε p' (archiveScalePair h rho) i).z=
      archiveTapGuardScale h i*(archiveParameterTap g a ε p rho i).z
  rw [fold p',fold p]
  by_cases fourth : i=3
  · simp only [ite_eq_left fourth,archiveTapGuardScale,archiveScalePair]
    rw [n,q,an,ad,forward_fifth_hom]
    constructor
    · rfl
    · ring
  · simp only [ite_eq_right fourth,archiveTapGuardScale,mul_one,one_mul]
    rw [n,q,forward_P_hom]
    exact ⟨rfl,trivial⟩

private theorem archive_parameter_rear_guard (g v h : R) (p : Fin 6→Pair R) (i : Fin 4) :
    let B:=archiveParameterRear g v p i
    let B':=archiveParameterRear g v (archiveRescaleDeck h p) i
    let s:=archiveCoordinateFactor h (archiveOpeningIndex i)
    B'.x=(s*h^4)*B.x ∧ B'.z=(s^3*h^4)*B.z := by
  let p':=archiveRescaleDeck h p
  let z:=archiveOpeningIndex i
  let s:=archiveCoordinateFactor h z
  have q : g*(p' z).z=s*(g*(p z).z) := by
    change g*(s*(p z).z)=_
    ring
  have y : (p' z).z-(p' z).x=s*((p z).z-(p z).x) := by
    change s*(p z).z-s*(p z).x=_
    ring
  have fold (x : Fin 6→Pair R) : archiveParameterRear g v x i=
      ⟨archivedBE v (g*(x z).z) ((x z).z-(x z).x) (archiveParameterE g v x i) (archiveParameterO g v x i),
       archivedZE v (g*(x z).z) ((x z).z-(x z).x) (archiveParameterE g v x i) (archiveParameterO g v x i)⟩:=rfl
  change (archiveParameterRear g v p' i).x=(s*h^4)*(archiveParameterRear g v p i).x ∧
    (archiveParameterRear g v p' i).z=(s^3*h^4)*(archiveParameterRear g v p i).z
  rw [fold p',fold p]
  change archivedBE v (g*(p' z).z) ((p' z).z-(p' z).x) (archiveParameterE g v p' i)
      (archiveParameterO g v p' i)=_ ∧
    archivedZE v (g*(p' z).z) ((p' z).z-(p' z).x) (archiveParameterE g v p' i)
      (archiveParameterO g v p' i)=_
  rw [q,y,archive_parameter_E_guard,archive_parameter_O_guard,rear_BE_hom,rear_ZE_hom]
  exact ⟨rfl,rfl⟩

private theorem archive_parameter_row_factors (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) :
    let x:=p (archiveOpeningIndex i)
    let T:=archiveParameterTap g a ε p rho i
    let B:=archiveParameterRear g v p i
    archiveParameterRow g v a ε p rho i=
      ![T.x*B.x,T.z*(g*x.z)*B.z,T.z*(x.z-x.x)*B.z] := by
  by_cases fourth : i=3
  · simp [archiveParameterRow,archiveParameterTap,archiveParameterRear,fourth]
  · simp [archiveParameterRow,archiveParameterTap,archiveParameterRear,fourth]

theorem archive_parameter_guard_row (g v h : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) :
    archiveParameterRow g v a ε (archiveRescaleDeck h p) (archiveScalePair h rho) i=
      fun j=>h^(archiveRowGuardPower i)*archiveParameterRow g v a ε p rho i j := by
  let p':=archiveRescaleDeck h p
  let rho':=archiveScalePair h rho
  let z:=archiveOpeningIndex i
  let s:=archiveCoordinateFactor h z
  let r:=archiveTapGuardScale h i
  let T:=archiveParameterTap g a ε p rho i
  let T':=archiveParameterTap g a ε p' rho' i
  let B:=archiveParameterRear g v p i
  let B':=archiveParameterRear g v p' i
  let power:=archiveRowGuardPower i
  let q:=g*(p z).z
  let y:=(p z).z-(p z).x
  let q' :=g*(p' z).z
  let y' :=(p' z).z-(p' z).x
  have scale : h^4*s^4*r=h^power:=archive_row_guard_power h i
  have qeq : q'=s*q := by change g*(s*(p z).z)=_;ring
  have yeq : y'=s*y := by change s*(p z).z-s*(p z).x=_;ring
  obtain ⟨N,W⟩:=archive_parameter_tap_guard g h a ε p rho i
  obtain ⟨D,Z⟩:=archive_parameter_rear_guard g v h p i
  change T'.x=s^3*r*T.x at N
  change T'.z=r*T.z at W
  change B'.x=(s*h^4)*B.x at D
  change B'.z=(s^3*h^4)*B.z at Z
  rw [archive_parameter_row_factors g v a ε p' rho' i,archive_parameter_row_factors g v a ε p rho i]
  funext j
  fin_cases j
  · change T'.x*B'.x=h^power*(T.x*B.x)
    rw [N,D,←scale]
    ring
  · change T'.z*q'*B'.z=h^power*(T.z*q*B.z)
    rw [W,qeq,Z,←scale]
    ring
  · change T'.z*y'*B'.z=h^power*(T.z*y*B.z)
    rw [W,yeq,Z,←scale]
    ring

theorem archive_omitted_guard_power (i : Fin 4) :
    archiveRowGuardPower (i.succAbove 0)+archiveRowGuardPower (i.succAbove 1)+
      archiveRowGuardPower (i.succAbove 2)=archiveMinorGuardPower i := by
  fin_cases i <;> decide

theorem archive_parameter_guard_minor (g v h : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) :
    incidenceDet (fun j=>archiveParameterRow g v a ε (archiveRescaleDeck h p)
      (archiveScalePair h rho) (i.succAbove j))=
      h^(archiveMinorGuardPower i)*incidenceDet (fun j=>archiveParameterRow g v a ε p rho (i.succAbove j)) := by
  have eq : (fun j=>archiveParameterRow g v a ε (archiveRescaleDeck h p)
      (archiveScalePair h rho) (i.succAbove j))=
      (fun j k=>h^(archiveRowGuardPower (i.succAbove j))*archiveParameterRow g v a ε p rho (i.succAbove j) k) :=
    funext (fun j=>archive_parameter_guard_row g v h a ε p rho (i.succAbove j))
  rw [eq,incidenceDet_row_scale,←pow_add,←pow_add,archive_omitted_guard_power]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
