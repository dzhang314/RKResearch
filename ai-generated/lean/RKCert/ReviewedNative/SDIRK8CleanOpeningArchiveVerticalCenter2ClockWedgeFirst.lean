module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockWedge
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FirstCongruence
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

@[expose] public section

/-! Diagonal first coefficients of the actual raw cofactors at fixed
V=2, reusing the cubic wedge quotient. Only the literal cubic is
differentiated; the quotient drops out at the cubic root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ConstantColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Cross
open IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R]

noncomputable def diagonalX (a : R) : R[X] := X+C a

noncomputable def literalRawG (u a : R) (i : Fin 4) : R :=
  (archiveRawNormalizedR (diagonalX a) (C u) (2:R[X]) i).coeff 1

noncomputable def wedgeSlopeScale (u a : R) : R :=
  (centerTwoPoly u).derivative.eval a*clockWedgeScale a

private theorem clockTaylor (u a : R) :
    centerTwoCubic (C u) (diagonalX a)=taylor a (centerTwoPoly u) := by
  rw [taylor_apply,center_two_poly_literal]
  simpa only [coe_compRingHom_apply,C_comp,X_comp,diagonalX] using
    (center_two_cubic_map (compRingHom (diagonalX a)) (C u) (X:R[X])).symm

private theorem scaled_contract_zero (f : Base→+*R) (a : R) (i : Fin 4) :
    (clockWedgeScale (diagonalX a)*
      contractCross (normalized (diagonalX a) (C (f baseOpening)) (2:R[X]) i)
        (clockWedgeQ (C.comp f) (diagonalX a))).coeff 0=
      clockWedgeScale a*contractCross (normalized a (f baseOpening) (2:R) i) (clockWedgeQ f a) := by
  rw [coeff_zero_eq_eval_zero]
  let e : R[X]→+*R := evalRingHom 0
  have xa : e (diagonalX a)=a := by
    change (diagonalX a).eval 0=a
    simp [diagonalX]
  have uc : e (C (f baseOpening))=f baseOpening := eval_C
  have fC : e.comp (C.comp f)=f := by
    apply RingHom.ext
    intro z
    change (C (f z)).eval 0=f z
    exact eval_C
  change e (clockWedgeScale (diagonalX a)*
    contractCross (normalized (diagonalX a) (C (f baseOpening)) (2:R[X]) i)
      (clockWedgeQ (C.comp f) (diagonalX a)))=_
  simp only [map_mul,contract_cross_map,normalized_map,clock_wedge_q_map,xa,uc,
    fC,clockWedgeScale,map_neg,map_pow,map_ofNat]

theorem raw_diagonal_first_wedge (f : Base→+*R) (a : R)
    (root : centerTwoCubic (f baseOpening) a=0) :
    let u:=f baseOpening
    let q:=clockWedgeQ f a
    let z:=normalized a u (2:R)
    literalRawG u a 0=wedgeSlopeScale u a*contractCross (z 1) q ∧
      literalRawG u a 1= -(wedgeSlopeScale u a*contractCross (z 0) q) := by
  let u:=f baseOpening
  let g:=diagonalX a
  let q:=clockWedgeQ f a
  let z:=normalized a u (2:R)
  have c0 : (centerTwoCubic (C u) g).coeff 0=0 := by
    rw [clockTaylor,taylor_coeff_zero,center_two_poly_eval]
    exact root
  have c1 : (centerTwoCubic (C u) g).coeff 1=(centerTwoPoly u).derivative.eval a := by
    rw [clockTaylor,taylor_coeff_one]
  obtain ⟨r0,r1⟩:=literal_raw_wedge_factor (C.comp f) g
  have hu : (C.comp f) baseOpening=C u := rfl
  rw [hu] at r0 r1
  have sc (i : Fin 4) :
      (clockWedgeScale g*contractCross (normalized g (C u) (2:R[X]) i)
        (clockWedgeQ (C.comp f) g)).coeff 0=clockWedgeScale a*contractCross (z i) q :=
    scaled_contract_zero f a i
  constructor
  · change (archiveRawNormalizedR g (C u) (2:R[X]) 0).coeff 1=
      wedgeSlopeScale u a*contractCross (z 1) q
    rw [r0,mul_coeff_one,c0,c1,zero_mul,zero_add,sc]
    unfold wedgeSlopeScale
    ring
  · change (archiveRawNormalizedR g (C u) (2:R[X]) 1).coeff 1=
      -(wedgeSlopeScale u a*contractCross (z 0) q)
    rw [r1,coeff_neg,mul_coeff_one,c0,c1,zero_mul,zero_add,sc]
    unfold wedgeSlopeScale
    ring

theorem literal_diagonal_raw_const (u a : R) (i : Fin 4) :
    (archiveRawNormalizedR (diagonalX a) (C u) (2:R[X]) i).coeff 0=
      archiveRawNormalizedR a u (2:R) i := by
  rw [coeff_zero_eq_eval_zero]
  let e : R[X]→+*R := evalRingHom 0
  have g : e (diagonalX a)=a := by
    change (diagonalX a).eval 0=a
    simp [diagonalX]
  have v : e (C u)=u := eval_C
  change e (archiveRawNormalizedR (diagonalX a) (C u) (2:R[X]) i)=_
  rw [archive_raw_normalized_R_map,g,v,map_ofNat]

theorem literal_diagonal_gate_D (u a : R)
    (z0 : archiveRawNormalizedR a u (2:R) 0=0)
    (z1 : archiveRawNormalizedR a u (2:R) 1=0) :
    (rawGatePoly u (2:R)).derivative.eval a=
      literalRawG u a 0*archiveRawNormalizedR a u (2:R) 3-
        literalRawG u a 1*archiveRawNormalizedR a u (2:R) 2 := by
  let G:=diagonalX a
  let e : R[X]→+*R[X] := compRingHom G
  have gx : e (X:R[X])=G := X_comp
  have gu : e (C u)=C u := C_comp
  have gv : e (C (2:R))=(2:R[X]) := by
    change (C (2:R)).comp G=(2:R[X])
    rw [C_comp,map_ofNat]
  have t : rawGate G (C u) (2:R[X])=taylor a (rawGatePoly u (2:R)) := by
    rw [taylor_apply,rawGatePoly]
    change rawGate G (C u) (2:R[X])=e (rawGate (X:R[X]) (C u) (C (2:R)))
    rw [raw_gate_map e,gx,gu,gv]
  rw [←taylor_coeff_one,←t]
  let p : Fin 4→R[X] := fun i=>archiveRawNormalizedR G (C u) (2:R[X]) i
  let r : Fin 4→R := fun i=>archiveRawNormalizedR a u (2:R) i
  have h (i : Fin 4) : (p i).coeff 0=r i := literal_diagonal_raw_const u a i
  have n0 : r 0=0 := z0
  have n1 : r 1=0 := z1
  change (p 0*p 3-p 1*p 2).coeff 1=(p 0).coeff 1*r 3-(p 1).coeff 1*r 2
  simp only [coeff_sub,mul_coeff_one,h,n0,n1,zero_mul,zero_add]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
