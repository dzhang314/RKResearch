module

public import CloneRows
public import CloneAffinePolynomials
public import CardPayout
public import LowSevenNative
public import HighClockTaps

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset Polynomial ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 160000
set_option maxHeartbeats 0

def nOld (r : Fin 2) := 8+r.val
def oldAddr (r : Fin 2) (i : Fin (nOld r)) : Nat := (oldNodeIds[r.val]!)[i.val]!
noncomputable def site (r : Fin 2) (i : Fin (nOld r)) : ℝ := v (oldAddr r i)
noncomputable def xFresh (r : Fin 2) : ℝ := v (freshIds[r.val]!)
def embedded (r : Fin 2) (i : Fin (nOld r)) : Fin 10 := ⟨i.val,by
  have hi:=i.isLt
  unfold nOld at hi
  omega⟩

theorem oldAddrFinal : ∀ (r : Fin 2) (i : Fin (nOld r)),
    oldAddr r i=nodeAddr (embedded r i) := by decide +kernel

theorem conjunctDistinct (r : Fin 2) : Function.Injective (site r) := by
  intro i j he
  unfold site at he
  rw [oldAddrFinal r i,oldAddrFinal r j] at he
  have e : embedded r i=embedded r j := distinct_nodes he
  exact Fin.ext (congrArg (fun k:Fin 10=>k.val) e)

private theorem oldLength : ∀ r : Fin 2,(oldNodeIds[r.val]!).size=nOld r :=
  by decide +kernel
private theorem oldIndexList : ∀ r : Fin 2,
    (oldNodeIds[r.val]!).toList=(List.finRange (nOld r)).map (oldAddr r) :=
  by decide +kernel
private theorem oldListSite (r : Fin 2) :
    (oldNodeIds[r.val]!).toList.map v=(List.finRange (nOld r)).map (site r) := by
  rw [oldIndexList r,List.map_map]
  rfl

def rawDrop (r : Fin 2) (i : Fin (nOld r)) := leaveOut (List.finRange (nOld r)) i.val
private theorem indexDropCheck : ∀ (r : Fin 2) (i : Fin (nOld r)),
    (rawDrop r i).Nodup ∧ (rawDrop r i).toFinset=univ.erase i := by decide +kernel
private theorem siteDrop (r : Fin 2) (i : Fin (nOld r)) :
    leaveOut ((oldNodeIds[r.val]!).toList.map v) i.val=(rawDrop r i).map (site r) := by
  rw [oldListSite r]
  simp [rawDrop,leaveOut]

private theorem ordinaryCardModel (r : Fin 2) (i : Fin (nOld r)) :
    pol (poly arReal (leaveOut ((oldNodeIds[r.val]!).toList.map v) i.val))=
      rootProd univ (site r) i := by
  rw [poly_as_prod,siteDrop,List.map_map,rootProd,←(indexDropCheck r i).2]
  rw [List.prod_toFinset _ (indexDropCheck r i).1]
  simp [Function.comp_def]

private theorem denModel (r : Fin 2) (i : Fin (nOld r)) :
    (rootProd univ (site r) i).eval (site r i)=den univ (site r) i := by
  simp [rootProd,den,Polynomial.eval_prod]

private theorem omittedRep (r : Fin 2) (i : Fin (nOld r)) :
    RList (ordinaryNodeCard (refs (oldNodeIds[r.val]!)) i.val)
      (poly arReal (leaveOut ((oldNodeIds[r.val]!).toList.map v) i.val)) := by
  apply polyRep
  simpa [refs,leaveOut] using dataRep (leaveOut (oldNodeIds[r.val]!).toList i.val)

private theorem siteRep (r : Fin 2) (i : Fin (nOld r)) :
    Represents (refs (oldNodeIds[r.val]!))[i.val]! (site r i) := by
  have h : i.val<(oldNodeIds[r.val]!).size := by rw [oldLength]; exact i.isLt
  simpa [refs,getElem!_pos,h,site,oldAddr] using immediate (oldAddr r i)

theorem nativeInvDen (r : Fin 2) (i : Fin (nOld r)) :
    Represents (omDen (refs (oldNodeIds[r.val]!)) i.val) ((den univ (site r) i)⁻¹) := by
  have e := inv_rep (evRep (siteRep r i) (omittedRep r i))
  rw [ev_is_eval,ordinaryCardModel,denModel] at e
  exact e

theorem nativeLag (r : Fin 2) (i : Fin (nOld r)) :
    Represents (scalarInterpolate r.val i.val) (lag univ (site r) (xFresh r) i) := by
  have hh := evRep (immediate (freshIds[r.val]!)) (omittedRep r i)
  rw [ev_is_eval,ordinaryCardModel] at hh
  exact mul_rep (nativeInvDen r i) hh

theorem trueCardinalConstant (r : Fin 2) :
    ∑ i:Fin (nOld r),lag univ (site r) (xFresh r) i=1 := by
  exact ERK11CloneLagrange.constant _ _ _ (conjunctDistinct r).injOn
    ⟨⟨0,by unfold nOld; omega⟩,Finset.mem_univ _⟩

theorem trueCardinalLinear (r : Fin 2) :
    ∑ i:Fin (nOld r),lag univ (site r) (xFresh r) i*site r i=xFresh r := by
  apply ERK11CloneLagrange.linear _ _ _ (conjunctDistinct r).injOn
  rw [Finset.card_univ,Fintype.card_fin]
  unfold nOld
  omega

theorem trueBarycentricMass (r : Fin 2) :
    ∑ i:Fin (nOld r),(den univ (site r) i)⁻¹=0 := by
  apply ERK11CloneLagrange.barycentric_zero _ _ (conjunctDistinct r).injOn
  rw [Finset.card_univ,Fintype.card_fin]
  unfold nOld
  omega

theorem trueDenNonzero (r : Fin 2) (i : Fin (nOld r)) : den univ (site r) i≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have he : i≠j := (Finset.mem_erase.mp hj).1.symm
  exact sub_ne_zero.mpr (fun h=>(he (conjunctDistinct r h)))

#print axioms nativeLag
#print axioms trueCardinalLinear
#print axioms trueBarycentricMass
end ERKPhysical.ClockMesh
