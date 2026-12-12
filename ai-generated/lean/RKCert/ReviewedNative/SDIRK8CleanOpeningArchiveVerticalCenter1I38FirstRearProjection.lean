module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38RearMomentCovectors
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01PairProjection
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact projections and right crosses in the moving rear plane.
The same front three-moment wedge is used in both identities. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Sparse (zeroMomentWedge)
open VerticalCenter2Cross (cross)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

private theorem i38_first_col_ext (a b : Segre.Col R) (ha : a.a=b.a) (hb : a.b=b.b)
    (hc : a.c=b.c) : a=b := by
  cases a; cases b; simp_all

theorem i38_y_first_rear_projection (g y : R) (nil : y^2=0) (p q : Vectors R) :
    Y g (view p q) (view (i38RearFirstBasis g y false) (i38RearFirstBasis g y true))=
      i38RearFirstCalibrate g y (zeroMomentWedge (i38RearFirstProject g y p) (i38RearFirstProject g y q)) := by
  let f:=a01PairVectors p q
  let b:=i38RearFirstBasis g y
  have tab (s : MomentSlot) (i j : Bool) :
      a01PairTable g (historicalWord s) f b i j=
        i38RearCalDot (i38RearFirstCovector g y s i) (i38RearFirstProject g y (f j)) := by
    change entry (FrontSlot.wordBasis g (historicalWord s)) (f j) (b i)=_
    rw [←historical_kernel_word]
    exact i38_entry_rear_first_covector g y nil (f j) s i
  change Y g (view (f false) (f true)) (view (b false) (b true))=_
  rw [←a01_pair_projection g f b]
  change a01Triple (a01PairTable g (historicalWord .mass) f b)
    (a01PairTable g (historicalWord .strict) f b) (a01PairTable g (historicalWord .clock) f b)=_
  simp only [a01Triple,detTwo,polar,tab]
  apply i38_first_col_ext <;>
    simp [i38RearCalDot,i38RearCalRow,i38RearFirstCalibrate,i38RearFirstCovector,zeroMomentWedge,cross,
      f,a01PairVectors] <;> ring

private theorem i38_rear_entry_linearity (M : Kernels R) (f p q : Vectors R) (c d : R) :
    entry M f (fun k=>c*p k+d*q k)=c*entry M f p+d*entry M f q := by
  simp only [entry,dotFour]
  ring

def i38RearHopFirstCovector (g y : R) (s : MomentSlot) : Segre.Col R :=
  add (scale (-2*g^2*(1+y)) (i38RearFirstCovector g y s false))
    (scale (2*g*(1+2*y)) (i38RearFirstCovector g y s true))

private theorem i38_first_rear_hop_entry (g y : R) (nil : y^2=0) (p : Vectors R) (s : MomentSlot) :
    entry (historicalKernel g s) p (rearHop g (1+y))=
      i38RearCalDot (i38RearHopFirstCovector g y s) (i38RearFirstProject g y p) := by
  rw [funext (i38_rear_hop_first_basis g y nil),i38_rear_entry_linearity,
    i38_entry_rear_first_covector g y nil,i38_entry_rear_first_covector g y nil]
  simp only [i38RearHopFirstCovector,add,scale,i38RearCalDot]
  ring

private theorem i38_right_cross_pair_literal (T M : Kernels R) (r p q : Vectors R) :
    rightCross T M r (view p q)=entry T p r*entry M q r-entry T q r*entry M p r := by
  exact (colCross_pair_forms T M (a01PairVectors p q) (a01PairVectors r r)).symm

private theorem i38_covector_wedge_literal (c d p q : Segre.Col R) :
    i38RearCalDot c p*i38RearCalDot d q-i38RearCalDot c q*i38RearCalDot d p=
      i38RearCalDot (zeroMomentWedge c d) (zeroMomentWedge p q) := by
  simp [i38RearCalDot,zeroMomentWedge,cross]
  ring

theorem i38_right_cross_first_rear_projection (g y : R) (nil : y^2=0)
    (p q : Vectors R) (s : MomentSlot) :
    rightCross (historicalKernel g .strict) (historicalKernel g s) (rearHop g (1+y)) (view p q)=
      i38RearCalDot (zeroMomentWedge (i38RearHopFirstCovector g y .strict)
        (i38RearHopFirstCovector g y s)) (zeroMomentWedge (i38RearFirstProject g y p)
          (i38RearFirstProject g y q)) := by
  rw [i38_right_cross_pair_literal]
  simp only [i38_first_rear_hop_entry g y nil,i38_covector_wedge_literal]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
