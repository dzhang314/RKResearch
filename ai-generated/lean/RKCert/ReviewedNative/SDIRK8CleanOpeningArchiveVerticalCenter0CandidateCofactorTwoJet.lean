module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateSideTwoJet
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentCofactors
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two side columns are transported by the same diagonal action.
Their cross product stays zero in the puncture-cube quotient,
regardless of the two moving front columns. Thus the actual raw
cofactors evaluated at the formal candidate have a cubic defect.
This file does not identify the candidate with the actual diagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter0TwoJet VerticalCenter0Sparse
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter2Cross (cross cross_scale det_as_cross contractCross)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open _root_.RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open _root_.RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.PrincipalPower

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_two_jet_point (f : R→+*S) (a v : R) :
    f (twoJetPoint a v)=twoJetPoint (f a) (f v) := by
  simp only [twoJetPoint,map_add,map_mul,map_pow]

private theorem map_zero_side (f : R→+*S) (right : Bool) (a u : R) :
    mapColumn f (zeroSideColumn right a u)=zeroSideColumn right (f a) (f u) := by
  have ee : mapKernel f (VerticalCenter0Sparse.e23 : Kernels R)=VerticalCenter0Sparse.e23 := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mapKernel,VerticalCenter0Sparse.e23,view,ArchiveQ0.wedge]
  cases right <;> simp [zeroSideColumn,Y_map,J_map,W_map,ee]

private theorem map_cross (f : R→+*S) (p q : Segre.Col R) (j : Fin 3) :
    f (cross p q j)=cross (mapColumn f p) (mapColumn f q) j := by
  fin_cases j <;> simp [cross,mapColumn]

private theorem diagonal_cross_zero (a v half : R) (p q : Segre.Col R)
    (zero : ∀j,cross p q j=0) (j : Fin 3) :
    cross (centerZeroDiagonalTwoJet a v half p) (centerZeroDiagonalTwoJet a v half q) j=0 := by
  let s:=centerZeroScale 14 a v half
  let t:=centerZeroScale 13 a v half
  have shape :
      cross (centerZeroDiagonalTwoJet a v half p) (centerZeroDiagonalTwoJet a v half q) j=
        (![s*t,s*s,t*s] : Fin 3→R) j*cross p q j := by
    fin_cases j <;> simp [cross,centerZeroDiagonalTwoJet,s,t] <;> ring
  rw [shape,zero,mul_zero]

private theorem scale_scale (s t : R) (p : Segre.Col R) :
    scale s (scale t p)=scale (s*t) p := by
  simp only [scale,mul_assoc]

/-- Only the exact centered cross hypothesis is used. The coefficient
ring may be the non-domain quotient by the actual puncture cube. -/
theorem center_zero_candidate_raw_R01_zero (a u v half : R)
    (inv : (2:R)*half=1) (nil : v^3=0)
    (zero : ∀j,cross (zeroSideColumn false a u) (zeroSideColumn true a u) j=0) :
    let g:=twoJetPoint a v
    archiveRawNormalizedR g u v 0=0 ∧ archiveRawNormalizedR g u v 1=0 := by
  let g:=twoJetPoint a v
  let c:=normalized g u v
  let σ:=-((ArchiveQ0.a2 v)^2)
  let di (r : Bool):=centerZeroDiagonalTwoJet a v half (zeroSideColumn r a u)
  have left : c 2=scale (-1:R) (scale σ (di false)) := by
    change scale (-1:R) (Y g (J g u) (W g v))=_
    exact congrArg (scale (-1:R)) (center_zero_candidate_side_two_jet false a u v half inv nil)
  have right : c 3=scale σ (di true) :=
    center_zero_candidate_side_two_jet true a u v half inv nil
  have cx (j : Fin 3) : cross (c 2) (c 3) j=0 := by
    rw [left,right,scale_scale,cross_scale]
    have e : cross (di false) (di true) j=0 := diagonal_cross_zero a v half _ _ zero j
    rw [e,mul_zero]
  constructor
  · change Segre.det (c 1) (c 2) (c 3)=0
    rw [det_as_cross]
    simp only [contractCross,cx,mul_zero,sub_zero,add_zero]
  · change -Segre.det (c 0) (c 2) (c 3)=0
    rw [det_as_cross]
    simp only [contractCross,cx,mul_zero,sub_zero,add_zero,neg_zero]

/-- The formal reciprocal candidate pays both cubic defects for
the original raw cofactors. The exact cubic root used to center
the construction is not the original diagonal. -/
theorem center_zero_candidate_raw_R01_divisible [IsDomain R] [CharZero R] (a u v half : R)
    (inv : (2:R)*half=1) (clean : u^2=1+2*u) (root : centerZeroCubic u a=0) :
    let g:=twoJetPoint a v
    v^3∣archiveRawNormalizedR g u v 0 ∧ v^3∣archiveRawNormalizedR g u v 1 := by
  let f:=jetMap v 3
  let g:=twoJetPoint a v
  have nil : (f v)^3=0 := jet_power_zero v 3
  have u₂ : (2:JetRing v 3)*f half=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg f inv
  have cross_zero (j : Fin 3) :
      cross (zeroSideColumn false (f a) (f u)) (zeroSideColumn true (f a) (f u)) j=0 := by
    simpa only [map_cross,map_zero_side,map_zero] using
      congrArg f (center_zero_side_cross_zero a u clean root j)
  obtain ⟨h0,h1⟩:=center_zero_candidate_raw_R01_zero (f a) (f u) (f v) (f half) u₂ nil cross_zero
  have mg : f g=twoJetPoint (f a) (f v) := map_two_jet_point f a v
  have get (i : Fin 4) (h : archiveRawNormalizedR (twoJetPoint (f a) (f v)) (f u) (f v) i=0) :
      v^3∣archiveRawNormalizedR g u v i := by
    suffices n : Near v 3 (archiveRawNormalizedR g u v i) 0 by
      simpa only [Near,sub_zero] using n
    apply (near_iff_jet v 3 _ _).2
    change f (archiveRawNormalizedR g u v i)=f 0
    rw [archive_raw_normalized_R_map,mg,map_zero]
    exact h
  exact ⟨get 0 h0,get 1 h1⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
