module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveProjectiveTables
public import RKCert.ReviewedNative.SDIRK8HybridOrderedCoordinates
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHomogeneousFit
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentDirectOrdinaryIncidence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Original-tableau calibration for arbitrary homogeneous fourth pairs.
The strict first entry survives in the actual field even when all its
integral table entries reduce to zero. The ordinary three-row determinant
needs only the ordered cross fits, not a surviving first pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective

open SmallProjectiveCubicCut RegularClock GradedPathHeight GradedPathHeight.MiddlePencil
open ShiftedWords ShiftedProbes CubicReads DelayedRatio Hybrid
open Moment

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_projective_table_scale (F : Frame A b g) (ng : g≠0)
    (p q : Pair K) (pf : p.fits (nodes A (F.spine.node 3)))
    (qf : q.fits (1-nodes A (F.spine.node 6)))
    (w : List (Option K)) (budget : w.length≤1) :
    projectiveArchiveTable g (F.t/g) (F.u/g) p q w =
      orderedScaleTable ((161280:K)/g^6) (sideWeight (-q.z)) (sideWeight p.z)
        (originalRegularTable F (w.map (markCode g))) := by
  let u:=F.t/g
  let v:=F.u/g
  let a:=nodes A (F.spine.node 3)
  let d:=1-nodes A (F.spine.node 6)
  have up : g*u=F.t := by change g*(F.t/g)=F.t; rw [mul_comm,div_mul_cancel₀ _ ng]
  have vp : g*v=F.u := by change g*(F.u/g)=F.u; rw [mul_comm,div_mul_cancel₀ _ ng]
  funext i j
  change archivePairedShift (archiveCells g u v w) p q i j = _
  rw [archive_homogeneous_shift (archiveCells g u v w) p q a d pf qf i j,
    archive_cells_trace_scale g u v ng w budget,up,vp,shifted_mul,original_regular_shifted]
  cases i <;> cases j <;> simp [orderedScaleTable,sideWeight,mulTwo,signRow] <;> ring

private theorem actual_regular_strict_ne (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    originalRegularTable F [.hop g] false false≠0 := by
  have walk : ∃j,Steps (edgeMatrix A g) b 9 j :=
    ⟨F.spine.node 0,F.spine.node 1,F.spine.edge 0,F.spine.node 2,F.spine.edge 1,
      F.spine.node 3,F.spine.edge 2,F.spine.node 4,F.spine.edge 3,
      F.spine.node 5,F.spine.edge 4,F.spine.node 6,F.spine.edge 5,
      F.spine.node 7,F.spine.edge 6,F.spine.node 8,F.spine.edge 7,
      F.spine.node 9,F.spine.edge 8,F.spine.terminal⟩
  obtain ⟨J,_,_,_,couple⟩:=Frame.original_full_chain_heads_live o F.width.le lo ng hd walk
  have same (i : Fin 10) : J.spine.node i=F.spine.node i :=
    Fin.ext ((J.index i).trans (F.index i).symm)
  have et : J.t=F.t := by unfold Frame.t; rw [same]
  have eu : J.u=F.u := by unfold Frame.u; rw [same]
  rw [et,eu] at couple
  exact couple

theorem actual_projective_geometry (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (p q : Pair K) (pf : p.fits (nodes A (F.spine.node 3)))
    (qf : q.fits (1-nodes A (F.spine.node 6))) :
    let m:=projectiveArchiveTable g (F.t/g) (F.u/g) p q []
    let c:=projectiveArchiveTable g (F.t/g) (F.u/g) p q [some 0]
    let t:=projectiveArchiveTable g (F.t/g) (F.u/g) p q [none]
    Gates m c t ∧ OrderedCrossCoordinates (nodes A (F.spine.node 4))
      (nodes A (F.spine.node 5)) m c t ∧ t false false≠0 := by
  let u:=F.t/g
  let v:=F.u/g
  let k:=(161280:K)/g^6
  let rwgt:=sideWeight (-q.z)
  let cwgt:=sideWeight p.z
  let e:=regular g (nodes A (F.spine.node 3))
  let a:=regular g (nodes A (F.spine.node 6))
  have ends:=F.ends o lo ng hd
  have gc : Gates (originalRegularTable F []) (originalRegularTable F [.mark 0])
      (originalRegularTable F [.hop g]) :=
    supported_gates F o e a
      (fun j=>by cases j <;> exact (by decide : 3≤3))
      (fun i=>by cases i <;> exact (by decide : 3≤3))
      (FifthTap.front_regular F ends) (FifthTap.rear_regular F ends)
  have cc : OrderedCrossCoordinates (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5))
      (originalRegularTable F []) (originalRegularTable F [.mark 0])
      (originalRegularTable F [.hop g]) :=
    supported_ordered_coordinates F o e a
      (fun j=>by cases j <;> exact (by decide : 3≤3))
      (fun i=>by cases i <;> exact (by decide : 3≤3))
      (FifthTap.front_regular F ends) (FifthTap.rear_regular F ends)
  have em : projectiveArchiveTable g u v p q []=orderedScaleTable k rwgt cwgt (originalRegularTable F []) :=
    actual_projective_table_scale F ng p q pf qf [] (by change (0:ℕ)≤1; decide)
  have ec : projectiveArchiveTable g u v p q [some 0]=
      orderedScaleTable k rwgt cwgt (originalRegularTable F [.mark 0]) :=
    actual_projective_table_scale F ng p q pf qf [some 0] (by change (1:ℕ)≤1; decide)
  have et : projectiveArchiveTable g u v p q [none]=
      orderedScaleTable k rwgt cwgt (originalRegularTable F [.hop g]) :=
    actual_projective_table_scale F ng p q pf qf [none] (by change (1:ℕ)≤1; decide)
  dsimp only
  rw [em,ec,et]
  refine ⟨gc.scale k k rwgt cwgt,cc.scale k k rwgt cwgt,?_⟩
  change k*1*1*originalRegularTable F [.hop g] false false≠0
  rw [mul_one,mul_one]
  exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 6 ng))
    (actual_regular_strict_ne F o lo ng hd)

/-- Arbitrary integral or nonintegral fourth pairs and arbitrary
cross-table factors pay the same literal ordinary minor. Only the
original field beta guard is used; no fitted denominator is inverted. -/
theorem actual_projective_deck_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (p q : Pair K) (pf : p.fits (nodes A (F.spine.node 3)))
    (qf : q.fits (1-nodes A (F.spine.node 6)))
    (m c t : Two K)
    (coord : OrderedCrossCoordinates (nodes A (F.spine.node 4))
      (nodes A (F.spine.node 5)) m c t) (i j h k : Bool) :
    homDeckMinor g (F.t/g) (F.u/g) (projectiveDeck g (F.t/g) p q m c t i j h k)=0 := by
  let u:=F.t/g
  let v:=F.u/g
  let x:=g⁻¹
  let a:=fun l=>x*physicalSixClocks F l
  let P:=projectiveDeck g u p q m c t i j h k
  have hx : x*g=1 := inv_mul_cancel₀ ng
  have up : g*u=F.t := by change g*(F.t/g)=F.t; rw [mul_comm,div_mul_cancel₀ _ ng]
  have fit (l : Fin 6) : (P l).1=(P l).2*physicalSixClocks F l := by
    fin_cases l
    · change g*(1+u)=1*nodes A (F.spine.node 1)
      rw [show g*(1+u)=g+g*u by ring,up]
      unfold Frame.t
      ring
    · change g*(1+2*u)=1*nodes A (F.spine.node 2)
      have e:=(F.ends o lo ng hd).front_clock
      rw [show g*(1+2*u)=g+2*(g*u) by ring,up]
      linear_combination -e
    · exact pf
    · change rowCrossAt t c i j=rowCrossAt t m i j*nodes A (F.spine.node 4)
      rw [coord.row i j]
      ring
    · change colCrossAt t c h k=colCrossAt t m h k*nodes A (F.spine.node 5)
      rw [coord.column h k]
      ring
    · change q.z-q.x=q.z*nodes A (F.spine.node 6)
      change q.x=q.z*(1-nodes A (F.spine.node 6)) at qf
      rw [qf]
      ring
  have actual (l : Fin 6) : (P l).1=g*(P l).2*a l := by
    rw [fit l]
    change (P l).2*physicalSixClocks F l=g*(P l).2*(x*physicalSixClocks F l)
    linear_combination -((P l).2*physicalSixClocks F l)*hx
  have gone : ordinaryDeckMinor x u v a=0 :=
    actual_direct_ordinary_deck_minor F o lo ng hd clean sourceOnly opposite x a hx (fun l=>rfl)
  exact homDeckMinor_zero g x u v P a hx actual opposite gone

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
