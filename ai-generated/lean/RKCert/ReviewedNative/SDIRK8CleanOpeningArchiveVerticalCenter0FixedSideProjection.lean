module

public import RKCert.ReviewedNative.SegreProjectedHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateCofactorTwoJet
import Mathlib.Tactic.Ring

@[expose] public section

/-! The fixed-cofactor projected side in the actual normalized
exterior pencil. Its candidate polynomial has a coordinatewise
cubic factor when the exact centered pair sums to zero. This
is a symbolic input to the signed projection read, not arithmetic
or an assertion that the candidate is the actual diagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn normalized_map)
open VerticalCenter0TwoJet SegreProjectedHead
open VerticalCenter0Sparse (zeroSideColumn normalized_two_zero_scale normalized_three_zero_scale)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)
open _root_.RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open _root_.RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.PrincipalPower

variable {R S : Type*} [CommRing R] [CommRing S]

def fixedSideProjection (g u v r s : R) : Segre.Col R :=
  add (scale r (normalized g u v 2)) (scale s (normalized g u v 3))

private theorem map_fixed_sum (f : R→+*S) (r s : R) (a b : Segre.Col R) :
    mapColumn f (add (scale r a) (scale s b))=
      add (scale (f r) (mapColumn f a)) (scale (f s) (mapColumn f b)) := by
  simp only [mapColumn,add,scale,map_add,map_mul]

theorem fixed_side_projection_map (f : R→+*S) (g u v r s : R) :
    mapColumn f (fixedSideProjection g u v r s)=
      fixedSideProjection (f g) (f u) (f v) (f r) (f s) := by
  simp only [fixedSideProjection,map_fixed_sum,normalized_map]

/-- The names r,s are frozen coefficients, not the moving R₂,R₃.
This is the exact sign of K in the original normalized columns. -/
theorem fixed_side_projection_exterior (g u v r s : R) :
    fixedSideProjection g u v r s=
      scale (-1) (Y g (subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))) (W g v)) := by
  change add (scale r (scale (-1) (Y g (J g u) (W g v))))
    (scale s (Y g (W g u) (W g v)))=_
  rw [Y_sub_left,Y_scale_left,Y_scale_left]
  simp only [add,scale,subColumn]
  congr 1 <;> ring

noncomputable def fixedSideCandidate (a u r s : R) : Segre.Col R[X] :=
  fixedSideProjection (twoJetPoint (C a) X) (C u) X (C r) (C s)

noncomputable def fixedSideDiagonal (a u r s : R) : Segre.Col R[X] :=
  fixedSideProjection (X+C a) (C u) 0 (C r) (C s)

private theorem fixed_projection_nil_zero (a u v half r s : R)
    (inv : (2:R)*half=1) (nil : v^3=0)
    (rel : fixedSideProjection a u 0 r s=⟨0,0,0⟩) :
    fixedSideProjection (twoJetPoint a v) u v r s=⟨0,0,0⟩ := by
  let g:=twoJetPoint a v
  let σ:=-((ArchiveQ0.a2 v)^2)
  let di:=centerZeroDiagonalTwoJet a v half
  have left : normalized g u v 2=scale (-1:R) (scale σ (di (zeroSideColumn false a u))) := by
    change scale (-1:R) (Y g (J g u) (W g v))=_
    exact congrArg (scale (-1:R)) (center_zero_candidate_side_two_jet false a u v half inv nil)
  have right : normalized g u v 3=scale σ (di (zeroSideColumn true a u)) :=
    center_zero_candidate_side_two_jet true a u v half inv nil
  have wire : scale (16:R) (fixedSideProjection g u v r s)=
      scale (-σ) (di (fixedSideProjection a u 0 r s)) := by
    simp only [fixedSideProjection,left,right,normalized_two_zero_scale,normalized_three_zero_scale,
      di,centerZeroDiagonalTwoJet,add,scale]
    congr 1 <;> ring
  have paid : (half^4: R)*16=1 := calc
    _=((2:R)*half)^4 := by ring
    _=_ := by rw [inv,one_pow]
  have zn : scale (16:R) (fixedSideProjection g u v r s)=(⟨0,0,0⟩:Segre.Col R) := by
    rw [wire,rel]
    simp only [di,centerZeroDiagonalTwoJet,scale,mul_zero]
  have unscale := congrArg (scale (half^4:R)) zn
  simpa only [scale,←mul_assoc,paid,one_mul,mul_zero] using unscale

/-- The valuation-ring candidate is specialized at formal X,
not divided by any actual ring element in this theorem. -/
theorem fixed_side_candidate_cube (a u half r s : R) (inv : (2:R)*half=1)
    (rel : fixedSideProjection a u 0 r s=⟨0,0,0⟩) :
    ∃ q : Segre.Col R[X],fixedSideCandidate a u r s=scale ((X:R[X])^3) q := by
  let f:=jetMap (X:R[X]) 3
  let m:=f.comp (C : R→+*R[X])
  have nil : (f (X:R[X]))^3=0 := jet_power_zero (X:R[X]) 3
  have two : (2:JetRing (X:R[X]) 3)*m half=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg m inv
  have relm : fixedSideProjection (m a) (m u) 0 (m r) (m s)=⟨0,0,0⟩ := by
    have e:=congrArg (mapColumn m) rel
    rw [fixed_side_projection_map,map_zero] at e
    simpa only [mapColumn,map_zero] using e
  have read : mapColumn f (fixedSideCandidate a u r s)=
      fixedSideProjection (twoJetPoint (m a) (f X)) (m u) (f X) (m r) (m s) := by
    simp only [fixedSideCandidate,fixed_side_projection_map,map_two_jet_point,m,RingHom.comp_apply]
  have z : mapColumn f (fixedSideCandidate a u r s)=⟨0,0,0⟩ :=
    read.trans (fixed_projection_nil_zero (m a) (m u) (f X) (m half) (m r) (m s) two nil relm)
  have div (p : R[X]) (h : f p=0) : (X:R[X])^3∣p := by
    have q : Near (X:R[X]) 3 p 0 := (near_iff_jet (X:R[X]) 3 p 0).2 (by simpa only [map_zero] using h)
    simpa only [Near,sub_zero] using q
  exact column_shift_of_dvd _ 3
    (div _ (congrArg Segre.Col.a z)) (div _ (congrArg Segre.Col.b z)) (div _ (congrArg Segre.Col.c z))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
