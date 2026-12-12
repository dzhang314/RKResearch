module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveMiddleExteriorPush
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two actual middle-clock pairs use only the a/b
coordinates of the four signed normalized columns. Neither
a center restriction nor a nonzero factor is needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.FrontSlot
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

private theorem Y_plus_left (g : R) (p q k : Kernels R) :
    Y g (addKernel p q) k=add (Y g p k) (Y g q k) := by
  have e : addKernel p q=subKernel p (scaleKernel (-1) q) := by
    funext i j
    simp [addKernel,subKernel,scaleKernel]
  rw [e,Y_sub_left,Y_scale_left]
  simp only [subColumn,add,scale,neg_one_mul,sub_neg_eq_add]

private theorem Y_plus_right (g : R) (p q k : Kernels R) :
    Y g k (addKernel p q)=add (Y g k p) (Y g k q) := by
  have e : addKernel p q=subKernel p (scaleKernel (-1) q) := by
    funext i j
    simp [addKernel,subKernel,scaleKernel]
  rw [e,Y_sub_right,Y_scale_right]
  simp only [subColumn,add,scale,neg_one_mul,sub_neg_eq_add]

private theorem front_W_col (g u v : R) (r : Fin 4→R) :
    Y g (W g u) (reducedRearWedge g v r)=
      subColumn (scale (-(r 0)) (normalized g u v 1)) (scale (r 2) (normalized g u v 3)) := by
  rw [reducedRearWedge,Y_sub_right,Y_scale_right,Y_scale_right]
  simp [normalized,subColumn,scale]

private theorem front_J_col (g u v : R) (r : Fin 4→R) :
    Y g (J g u) (reducedRearWedge g v r)=
      add (scale (r 0) (normalized g u v 0)) (scale (r 2) (normalized g u v 2)) := by
  rw [reducedRearWedge,Y_sub_right,Y_scale_right,Y_scale_right]
  simp [normalized,subColumn,scale,add,sub_eq_add_neg]

private theorem rear_W_col (g u v : R) (r : Fin 4→R) :
    Y g (reducedFrontWedge g u r) (W g v)=
      subColumn (scale (-(r 0)) (normalized g u v 2)) (scale (r 1) (normalized g u v 3)) := by
  rw [reducedFrontWedge,Y_sub_left,Y_scale_left,Y_scale_left]
  simp [normalized,subColumn,scale]

private theorem rear_J_col (g u v : R) (r : Fin 4→R) :
    Y g (reducedFrontWedge g u r) (J g v)=
      add (scale (r 0) (normalized g u v 0)) (scale (r 1) (normalized g u v 1)) := by
  rw [reducedFrontWedge,Y_sub_left,Y_scale_left,Y_scale_left]
  simp [normalized,subColumn,scale,add,sub_eq_add_neg]

theorem front_middle_denom_normalized (g u v : R) (r : Fin 4→R) :
    (reducedClockDeck g u v r 3).z=
      -(r 0*(normalized g u v 1).a)-r 2*(normalized g u v 3).a := by
  change leftCross (wordBasis g [none]) (wordBasis g []) (rearHop g u) (reducedRearWedge g v r)=_
  rw [front_empty_cross_read]
  change (Y g (W g u) (reducedRearWedge g v r)).a=_
  simp only [front_W_col,subColumn,scale,neg_mul]

theorem rear_middle_denom_normalized (g u v : R) (r : Fin 4→R) :
    (reducedClockDeck g u v r 4).z=
      -(r 0*(normalized g u v 2).a)-r 1*(normalized g u v 3).a := by
  change rightCross (wordBasis g [none]) (wordBasis g []) (rearHop g v) (reducedFrontWedge g u r)=_
  rw [rear_empty_cross_read]
  change (Y g (reducedFrontWedge g u r) (W g v)).a=_
  simp only [rear_W_col,subColumn,scale,neg_mul]

theorem front_middle_numerator_normalized (g u v : R) (r : Fin 4→R) :
    (reducedClockDeck g u v r 3).x=
      (cut g u+2*g)*(reducedClockDeck g u v r 3).z-
      g^2*(r 0*(normalized g u v 1).b+r 2*(normalized g u v 3).b)+
      (g*rearGuard u)*(r 0*(normalized g u v 0).a+r 2*(normalized g u v 2).a) := by
  let k:=reducedRearWedge g v r
  change leftCross (wordBasis g [none]) (wordBasis g [some 0]) (rearHop g u) k=_
  rw [front_mark_cross_read,front_middle_denom_normalized]
  change (Y g (view (rearHop g u) (rearClock g u)) k).a+
    2*g*(Y g (W g u) k).a+g^2*(Y g (W g u) k).b=_
  simp only [hop_clock_view_split,Y_plus_left,Y_scale_left,k,front_W_col,front_J_col,
    add,subColumn,scale,neg_mul]
  ring

theorem rear_middle_numerator_normalized (g u v : R) (r : Fin 4→R) :
    (reducedClockDeck g u v r 4).x=
      (1-2*g-cut g v)*(reducedClockDeck g u v r 4).z+
      g^2*(r 0*(normalized g u v 2).b+r 1*(normalized g u v 3).b)-
      (g*rearGuard v)*(r 0*(normalized g u v 0).a+r 1*(normalized g u v 1).a) := by
  let k:=reducedFrontWedge g u r
  change rightCross (wordBasis g [none]) (wordBasis g [some 0]) (rearHop g v) k=_
  rw [rear_mark_cross_read,rear_middle_denom_normalized]
  change (1-2*g)*(Y g k (W g v)).a-g^2*(Y g k (W g v)).b-
    (Y g k (view (rearHop g v) (rearClock g v))).a=_
  simp only [hop_clock_view_split,Y_plus_right,Y_scale_right,k,rear_W_col,rear_J_col,
    add,subColumn,scale,neg_mul]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
