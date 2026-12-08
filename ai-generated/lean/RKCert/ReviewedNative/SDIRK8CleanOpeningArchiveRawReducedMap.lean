module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalGuard
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Coefficient maps for the raw-R exterior deck. The normalized
middle read is mapped directly, so there is no cancellation of a
rear guard after specialization. The fifth pair uses the existing
homogeneous table equality. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
open SmallProjectiveCubicCut RegularClock IntegralWord FrontSlot NormalizedColumns ConstantColumns
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem reduced_cofactors_map (f : R→+*S) (g u v : R) (r : Fin 4→R) (i : Fin 4) :
    f (reducedCofactors g u v r i)=
      reducedCofactors (f g) (f u) (f v) (fun j=>f (r j)) i := by
  fin_cases i <;> simp [reducedCofactors,undo,residualCofactors,cut,rearGuard,map_ofNat]

private theorem hop_vector_map (f : R→+*S) (g v : R) :
    (fun i=>f (rearHop g v i))=rearHop (f g) (f v) := by
  funext i
  fin_cases i <;> simp [rearHop,a0,a1,a2,map_ofNat]

private theorem reduced_W_map (f : R→+*S) (g v : R) :
    mapKernel f (W g v)=W (f g) (f v) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,mapKernel,rearHop,rearHead,a0,a1,a2,map_ofNat]

private theorem reduced_J_map (f : R→+*S) (g v : R) :
    mapKernel f (J g v)=J (f g) (f v) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,view,wedge,mapKernel,scaleKernel,baseHop,reducedClock,map_ofNat]

private theorem kernel_scale_map (f : R→+*S) (a : R) (p : Kernels R) :
    mapKernel f (scaleKernel a p)=scaleKernel (f a) (mapKernel f p) := by
  funext i j
  exact map_mul f _ _

private theorem kernel_sub_map (f : R→+*S) (p q : Kernels R) :
    mapKernel f (subKernel p q)=subKernel (mapKernel f p) (mapKernel f q) := by
  funext i j
  exact map_sub f _ _

private theorem reduced_front_wedge_map (f : R→+*S) (g u : R) (r : Fin 4→R) :
    mapKernel f (reducedFrontWedge g u r)=
      reducedFrontWedge (f g) (f u) (fun j=>f (r j)) := by
  simp only [reducedFrontWedge,kernel_sub_map,kernel_scale_map,reduced_W_map,reduced_J_map]

private theorem reduced_rear_wedge_map (f : R→+*S) (g v : R) (r : Fin 4→R) :
    mapKernel f (reducedRearWedge g v r)=
      reducedRearWedge (f g) (f v) (fun j=>f (r j)) := by
  simp only [reducedRearWedge,kernel_sub_map,kernel_scale_map,reduced_W_map,reduced_J_map]

private theorem word_kernel_map (f : R→+*S) (g : R) (w : List (Option R)) :
    mapKernel f (wordBasis g w)=wordBasis (f g) (w.map (Option.map f)) := by
  funext i j
  exact wordBasis_map f g w i j

private theorem left_cross_map (f : R→+*S) (t m : Kernels R) (p : Vectors R) (w : Kernels R) :
    f (leftCross t m p w)=
      leftCross (mapKernel f t) (mapKernel f m) (fun i=>f (p i)) (mapKernel f w) := by
  simp only [leftCross,contract,wedge,leftPush,dotFour,mapKernel,map_add,map_sub,map_mul]

private theorem right_cross_map (f : R→+*S) (t m : Kernels R) (p : Vectors R) (w : Kernels R) :
    f (rightCross t m p w)=
      rightCross (mapKernel f t) (mapKernel f m) (fun i=>f (p i)) (mapKernel f w) := by
  simp only [rightCross,contract,wedge,push,dotFour,mapKernel,map_add,map_sub,map_mul]

private theorem left_read_map (f : R→+*S) (g u v : R) (r : Fin 4→R) (w : List (Option R)) :
    f (reducedLeftRead g u v r w)=
      reducedLeftRead (f g) (f u) (f v) (fun j=>f (r j)) (w.map (Option.map f)) := by
  simp only [reducedLeftRead,left_cross_map,word_kernel_map,hop_vector_map,reduced_rear_wedge_map,
    List.map_cons,List.map_nil,Option.map_none]

private theorem right_read_map (f : R→+*S) (g u v : R) (r : Fin 4→R) (w : List (Option R)) :
    f (reducedRightRead g u v r w)=
      reducedRightRead (f g) (f u) (f v) (fun j=>f (r j)) (w.map (Option.map f)) := by
  simp only [reducedRightRead,right_cross_map,word_kernel_map,hop_vector_map,reduced_front_wedge_map,
    List.map_cons,List.map_nil,Option.map_none]

theorem reduced_middle_map (f : R→+*S) (g u v : R) (r : Fin 4→R) (front : Bool) :
    archiveMapPair f (reducedMiddle g u v r front)=
      reducedMiddle (f g) (f u) (f v) (fun j=>f (r j)) front := by
  cases front
  · simp [reducedMiddle,archiveMapPair,right_read_map]
  · simp [reducedMiddle,archiveMapPair,left_read_map]

private theorem fifth_table_map (f : R→+*S) (g u v : R) (q : Fin 4→R)
    (w : List (Option R)) (i j : Bool) :
    f (archiveCofactorTable g u v q w i j)=
      archiveCofactorTable (f g) (f u) (f v) (fun k=>f (q k)) (w.map (Option.map f)) i j := by
  cases i <;> cases j <;> simp [archiveCofactorTable,archivePairedShift,archive_cells_map]

private theorem fifth_pair_map (f : R→+*S) (g u v : R) (q : Fin 4→R) :
    archiveMapPair f (archiveCofactorFifth g u v q)=
      archiveCofactorFifth (f g) (f u) (f v) (fun j=>f (q j)) := by
  simp [archiveMapPair,archiveCofactorFifth,fifth_table_map]

theorem reduced_fifth_map (f : R→+*S) (g u v : R) (r : Fin 4→R) :
    archiveMapPair f (reducedFifthPair g u v r)=
      reducedFifthPair (f g) (f u) (f v) (fun j=>f (r j)) := by
  have qeq : (fun i=>f (reducedCofactors g u v r i))=
      reducedCofactors (f g) (f u) (f v) (fun j=>f (r j)) :=
    funext (reduced_cofactors_map f g u v r)
  rw [←cofactor_fifth_reduced g u v r,fifth_pair_map,qeq,cofactor_fifth_reduced]

theorem reduced_deck_map (f : R→+*S) (g u v : R) (r : Fin 4→R) (i : Fin 6) :
    archiveMapPair f (reducedClockDeck g u v r i)=
      reducedClockDeck (f g) (f u) (f v) (fun j=>f (r j)) i := by
  fin_cases i
  · simp [reducedClockDeck,archiveMapPair]
  · simp [reducedClockDeck,archiveMapPair,map_ofNat]
  · simp [reducedClockDeck,archiveMapPair,reduced_cofactors_map]
  · exact reduced_middle_map f g u v r true
  · exact reduced_middle_map f g u v r false
  · simp [reducedClockDeck,archiveMapPair,reduced_cofactors_map]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R S : Type*} [CommRing R] [CommRing S]

theorem archive_raw_normalized_R_map (f : R→+*S) (g u v : R) (i : Fin 4) :
    f (archiveRawNormalizedR g u v i)=archiveRawNormalizedR (f g) (f u) (f v) i := by
  have det_map (a b c : Segre.Col R) :
      f (Segre.det a b c)=Segre.det (mapColumn f a) (mapColumn f b) (mapColumn f c) := by
    simp [Segre.det,mapColumn]
  fin_cases i <;> simp [archiveRawNormalizedR,cofactors,det_map,normalized_map]

theorem archive_raw_reduced_deck_map (f : R→+*S) (g u v : R) (i : Fin 6) :
    archiveMapPair f (archiveRawReducedDeck g u v i)=
      archiveRawReducedDeck (f g) (f u) (f v) i := by
  unfold archiveRawReducedDeck
  rw [reduced_deck_map]
  have h : (fun j=>f (archiveRawNormalizedR g u v j))=
      archiveRawNormalizedR (f g) (f u) (f v):=funext (archive_raw_normalized_R_map f g u v)
  rw [h]

theorem archive_raw_reduced_rho_map (f : R→+*S) (g u v : R) :
    archiveMapPair f (archiveRawReducedRho g u v)=
      archiveRawReducedRho (f g) (f u) (f v) := by
  unfold archiveRawReducedRho
  rw [reduced_fifth_map]
  have h : (fun j=>f (archiveRawNormalizedR g u v j))=
      archiveRawNormalizedR (f g) (f u) (f v):=funext (archive_raw_normalized_R_map f g u v)
  rw [h]

theorem archive_raw_divided_row_map (f : R→+*S) (g u v : R) (i : Fin 4) (k : Fin 3) :
    f (archiveRawDividedRow g u v i k)=archiveRawDividedRow (f g) (f u) (f v) i k := by
  have aeq : (fun j=>f (archiveCleanForwardNumerator u j))=archiveCleanForwardNumerator (f u) := by
    funext j
    fin_cases j <;> simp [archiveCleanForwardNumerator,map_ofNat]
  have peq : (fun j=>archiveMapPair f (archiveRawReducedDeck g u v j))=
      archiveRawReducedDeck (f g) (f u) (f v):=funext (archive_raw_reduced_deck_map f g u v)
  unfold archiveRawDividedRow
  rw [archive_divided_row_map,aeq,peq,archive_raw_reduced_rho_map]
  simp [map_ofNat]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
