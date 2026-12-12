module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticQ0Head
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticQ0Head
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! First low slots for all three primitive cofactors read by
the quadratic incidence sample. Remove only the exact two
diagonal powers in the normalized stock exterior cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard cut)
open ArchiveQ0.ExteriorPencil (Kernels Y)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (wScale jScale archive_rear_slots)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open RKResearch.Certified.PolynomialFourColumnGuard
open RKResearch.Certified.FiniteBranchSeparation

variable {R : Type*} [CommRing R]

def quadraticNormCofactor (g u v : R) (i : Fin 3) : R :=
  let Wu := W g u
  let Wv := W g v
  let Ju := J g u
  let Jv := J g v
  let Du := quadraticCross g u
  let Dv := quadraticCross g v
  let E := Y g Wu Wv
  match i with
  | 0 => Segre.det (Y g Wu Dv) (Y g Du Wv) E
  | 1 => Segre.det (Y g Ju Dv) (Y g Du Wv) E
  | _ => Segre.det (Y g Wu Dv) (Y g Du Jv) E

theorem quadratic_norm_cofactor_scale (g u v : R) (i : Fin 3) :
    quadraticNormCofactor g u v i=(wScale u*wScale v)*cofactors (normalized g u v) i.castSucc := by
  fin_cases i <;>
    simp [quadraticNormCofactor,quadraticCross,Y_sub_left,Y_sub_right,Y_scale_left,Y_scale_right,
      cofactors,normalized,Segre.det,subColumn,scale] <;> ring

variable {K : Type*} [Field K]

theorem quadratic_normalized_cofactors_order_three (u v : K[X])
    (face : quadraticCrossDiscriminant (v.coeff 0)=0)
    (wLive : (wScale u*wScale v).coeff 0≠0) (i : Fin 3) :
    (X:K[X])^3∣cofactors (normalized (X:K[X]) u v) i.castSucc := by
  obtain ⟨P,hP⟩:=quadratic_cross_left_split u
  obtain ⟨Q,hQ⟩:=quadratic_cross_right_split v face
  have columns (a b : Kernels K[X]) (E : Segre.Col K[X]) :
      (X:K[X])^3∣Segre.det (Y X a (quadraticCross X v)) (Y X (quadraticCross X u) b) E := by
    rw [hQ,hP,Y_scale_right,Y_scale_left]
    refine ⟨Segre.det (Y X a Q) (Y X P b) E,?_⟩
    simp only [Segre.det,scale]
    ring
  have h : (X:K[X])^3∣quadraticNormCofactor (X:K[X]) u v i := by
    fin_cases i <;> exact columns _ _ _
  rw [quadratic_norm_cofactor_scale] at h
  exact X_pow_dvd_of_trailing_mul _ _ wLive 3 h

/-- Exact relation between the directly normalized exterior
cofactors and the actual polynomial quotient. No inverse guard
is required in any subsequent finite arithmetic packet. -/
theorem actual_quadratic_cofactors_times_X_sq (u v : K[X])
    (live : rearGuard u*rearGuard v≠0) (i : Fin 3) :
    (X:K[X])^2*archiveSectionCofactors (X:K[X]) u v i.castSucc=
      undo (cut X u) (cut X v)
        (residualCofactors X (rearGuard u) (rearGuard v) (cofactors (normalized (X:K[X]) u v))) i.castSucc := by
  let g : K[X]:=X
  let L:=cofactors (normalized g u v)
  let q:=undo (cut g u) (cut g v) (residualCofactors g (rearGuard u) (rearGuard v) L)
  have raw : archivedRawClockCofactors g u v=cofactors (archiveColumns g u v) := by
    funext j
    fin_cases j <;> rfl
  have r : archivedRawClockCofactors g u v i.castSucc=
      g^2*(rearGuard u*rearGuard v)*q i.castSucc := by
    rw [raw,cofactors_shift (cut g u) (cut g v) (archiveColumns g u v),
      archive_normalized_columns g u v (archive_rear_slots g u v),cofactors_guard_columns]
    change undo (cut g u) (cut g v) (guardCofactors g (rearGuard u) (rearGuard v) L) i.castSucc=_
    fin_cases i <;> simp [q,undo,guardCofactors,residualCofactors] <;> ring_nf <;> simp
  have f : g^2*(rearGuard u*rearGuard v)*(g^2*archiveSectionCofactors g u v i.castSucc)=
      archivedRawClockCofactors g u v i.castSucc := by
    rw [archive_section_factor,archiveSectionGuard]
    ring
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (X_ne_zero (R:=K))) live) (f.trans r)

/-- Primitive q1 and q2 lose one fewer diagonal power than q0
in the same normalized source packet. -/
theorem actual_quadratic_q12_order_two_of_guards (u v : K[X])
    (face : quadraticCrossDiscriminant (v.coeff 0)=0)
    (live : rearGuard u*rearGuard v≠0)
    (wLive : (wScale u*wScale v).coeff 0≠0) :
    (X:K[X])^2∣archiveSectionCofactors (X:K[X]) u v 1 ∧
      (X:K[X])^2∣archiveSectionCofactors (X:K[X]) u v 2 := by
  let L:=cofactors (normalized (X:K[X]) u v)
  have a (i : Fin 3) : (X:K[X])^3∣L i.castSucc :=
    quadratic_normalized_cofactors_order_three u v face wLive i
  have join (D c : K[X]) (i : Fin 3) :
      (X:K[X])^4∣(X:K[X])*D*L i.castSucc+cut X c*L 0 := by
    have power : (X:K[X])^4=X*((X:K[X])^3) := by rw [←pow_succ']
    rw [power,cut]
    apply dvd_add
    · rw [mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (a i) _)
    · rw [mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (a 0) _)
  have strip (q r : K[X]) (eq : (X:K[X])^2*q=r) (dvd : (X:K[X])^4∣r) :
      (X:K[X])^2∣q := by
    have power : (X:K[X])^4=((X:K[X])^2)*((X:K[X])^2) := pow_add _ 2 2
    rw [power,←eq] at dvd
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)).mp dvd
  constructor
  · exact strip _ _ (actual_quadratic_cofactors_times_X_sq u v live 1) (join (rearGuard u) u 1)
  · exact strip _ _ (actual_quadratic_cofactors_times_X_sq u v live 2) (join (rearGuard v) v 2)

/-- Each primitive sample now needs at most 48 normalized
slots, not 50 raw slots or a rational inverse-guard fixture. -/
theorem actual_quadratic_cofactor_of_normalized_packet (u v candidate : K[X])
    (live : rearGuard u*rearGuard v≠0) (i : Fin 3) (cutoff : ℕ)
    (fit : (X:K[X])^(2+cutoff)∣
      undo (cut X u) (cut X v)
        (residualCofactors X (rearGuard u) (rearGuard v) (cofactors (normalized (X:K[X]) u v))) i.castSucc-
        (X:K[X])^2*candidate) :
    (X:K[X])^cutoff∣archiveSectionCofactors (X:K[X]) u v i.castSucc-candidate := by
  rw [←actual_quadratic_cofactors_times_X_sq u v live i,pow_add,←mul_sub] at fit
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)).mp fit

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
