module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Ingress
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ParameterRowScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A ring-level factorization of the actual omitted-row-three
incidence. Six powers come from the two rear marks, three from the
clock-row multipliers, and five from a cubic forward entry and the
opening wedge. No evaluated variable or guard is divided out. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open VerticalCenter1Sparse (rearScaledDeck ordinary_parameter_rear_slots_scale ordinary_parameter_to_divided)
open VerticalCenter2Suffix (omitThree ordinaryPair clockWedge ordinaryDet ordinary_det_factor)

variable {R : Type*} [CommRing R]

def quadraticI3ShortB (g v : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  archiveDividedBE v (g*x.z) (x.z-x.x) (archiveDividedE g v p (omitThree i))
    (archiveParameterO g v p (omitThree i))

def quadraticI3ShortZ (g v : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  archiveDividedZE v (g*x.z) (x.z-x.x) (archiveDividedE g v p (omitThree i))
    (archiveParameterO g v p (omitThree i))

def quadraticI3ShortA (g v : R) (a : Fin 3→R) (p : Fin 6→Pair R) (n : Fin 3→R) (i : Fin 3) : R :=
  archiveForwardP a (n i) (ordinaryPair p i).z*quadraticI3ShortB g v p i

def quadraticI3ShortWedge (p : Fin 6→Pair R) (n : Fin 3→R) (i j : Fin 3) : R :=
  n i*(ordinaryPair p j).z-(ordinaryPair p i).z*n j

def quadraticI3Short (g v : R) (a : Fin 3→R) (p : Fin 6→Pair R) (n : Fin 3→R) : R :=
  let A:=quadraticI3ShortA g v a p n
  let Z:=quadraticI3ShortZ g v p
  let W:=quadraticI3ShortWedge p n
  A 0*Z 1*Z 2*W 1 2-A 1*Z 0*Z 2*W 0 2+A 2*Z 0*Z 1*W 0 1

private theorem i3_short_forward (g x z : R) (a : Fin 3→R) :
    archiveForwardP a (g*x) (g*z)=g^3*archiveForwardP a x z := by
  simp only [archiveForwardP]
  ring

private theorem i3_short_row (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (n : Fin 3→R)
    (fits : ∀ i : Fin 3,(ordinaryPair p i).x=g*n i) (i : Fin 3) :
    archiveDividedRow g v a ε p rho (omitThree i)=
      ![g^3*quadraticI3ShortA g v a p n i,
        ε*(g*(ordinaryPair p i).z)*quadraticI3ShortZ g v p i,
        ε*((ordinaryPair p i).z-(ordinaryPair p i).x)*quadraticI3ShortZ g v p i] := by
  have hno : omitThree i≠3 := by
    change i.castSucc≠Fin.last 3
    exact Fin.castSucc_ne_last i
  have hP : archiveForwardP a (ordinaryPair p i).x (g*(ordinaryPair p i).z)=
      g^3*archiveForwardP a (n i) (ordinaryPair p i).z := by
    rw [fits i,i3_short_forward]
  unfold archiveDividedRow
  simp only [if_neg hno]
  funext j
  fin_cases j
  · change archiveForwardP a (ordinaryPair p i).x (g*(ordinaryPair p i).z)*quadraticI3ShortB g v p i=
      g^3*quadraticI3ShortA g v a p n i
    rw [quadraticI3ShortA,hP,mul_assoc]
  · rfl
  · rfl

theorem quadratic_I3_short_divided_factor (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (n : Fin 3→R)
    (fits : ∀ i : Fin 3,(ordinaryPair p i).x=g*n i) :
    incidenceDet (fun i=>archiveDividedRow g v a ε p rho (omitThree i))=
      (g^5*ε^2)*quadraticI3Short g v a p n := by
  have hw (i j : Fin 3) : clockWedge (ordinaryPair p i) (ordinaryPair p j)=
      g*quadraticI3ShortWedge p n i j := by
    rw [clockWedge,quadraticI3ShortWedge,fits i,fits j]
    ring
  have rows : (fun i=>archiveDividedRow g v a ε p rho (omitThree i))=
      (fun i=>![g^3*quadraticI3ShortA g v a p n i,
        ε*(g*(ordinaryPair p i).z)*quadraticI3ShortZ g v p i,
        ε*((ordinaryPair p i).z-(ordinaryPair p i).x)*quadraticI3ShortZ g v p i]) :=
    funext (i3_short_row g v a ε p rho n fits)
  rw [rows,ordinary_det_factor ε g (fun i=>g^3*quadraticI3ShortA g v a p n i)
    (quadraticI3ShortZ g v p) (ordinaryPair p)]
  unfold ordinaryDet quadraticI3Short
  rw [hw 1 2,hw 0 2,hw 0 1]
  ring

theorem quadratic_I3_short_factor (g u v : R) (q : Fin 4→R) (p : Fin 6→Pair R) (n : Fin 3→R)
    (deck : archiveCofactorDeck g u v q=rearScaledDeck g g p)
    (fits : ∀ i : Fin 3,(ordinaryPair p i).x=g*n i) :
    archivePrimitiveI3 g u v q=
      g^14*((ordinaryPair p 0).z*(ordinaryPair p 1).z*(ordinaryPair p 2).z*
        (archiveBeta v)^2*(2+4*u)^2*quadraticI3Short g v (archiveCleanForwardNumerator u) p n) := by
  let a:=archiveCleanForwardNumerator u
  let ε:=2+4*u
  let rho : Pair R:=⟨0,0⟩
  let w : Fin 3→R:=fun i=>g*(ordinaryPair p i).z
  have hs (i : Fin 3) : i.castSucc=omitThree i := Fin.ext rfl
  have hr : (fun i=>archiveParameterRow g v a ε (rearScaledDeck g g p) rho (omitThree i))=
      (fun i k=>(g*g)*archiveParameterRow g v a ε p rho (omitThree i) k) :=
    funext (fun i=>ordinary_parameter_rear_slots_scale g v g g a ε p rho rho i)
  have hd : (fun i=>archiveParameterRow g v a ε p rho (omitThree i))=
      (fun i k=>w i*(archiveDividedColumnScale v k*archiveDividedRow g v a ε p rho (omitThree i) k)) :=
    funext (fun i=>ordinary_parameter_to_divided g v a ε p rho i)
  have hwp : w 0*w 1*w 2=g^3*((ordinaryPair p 0).z*(ordinaryPair p 1).z*(ordinaryPair p 2).z) := by
    dsimp only [w]
    ring
  have hcp : archiveDividedColumnScale v 0*archiveDividedColumnScale v 1*
      archiveDividedColumnScale v 2=(archiveBeta v)^2 := by
    change 1*archiveBeta v*archiveBeta v=_
    ring
  change incidenceDet (fun i=>archiveParameterRow g v a ε (archiveCofactorDeck g u v q) rho i.castSucc)=_
  simp only [hs,deck]
  rw [hr,incidenceDet_row_scale,hd,incidenceDet_row_column_scale,hwp,hcp,
    quadratic_I3_short_divided_factor g v a ε p rho n fits]
  change _=g^14*((ordinaryPair p 0).z*(ordinaryPair p 1).z*(ordinaryPair p 2).z*
    (archiveBeta v)^2*ε^2*quadraticI3Short g v a p n)
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
