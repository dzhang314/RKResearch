module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningNodalRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Substitute the literal paid scalar clock reads into all four
incidence rows. Their common scale on each row is retained even if
it vanishes. The fourth and middle clocks are still the actual ones,
not yet recovered from any calibrated clock fractions. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open ShiftedWords CubicReads DelayedRatio

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def nodalScale (F : Frame A b g) (j : Fin 4) :=
  let p:=F.spine.node (firstFourSite j)
  let a:=nodes A (F.spine.node 6)
  g^6*clockProduct (a::interiorTags F j) (nodes A p)

def scalarAcceleratorRead (F : Frame A b g) (j : Fin 4) :=
  2*g*signedRawProfile g F.u ((nodes A (F.spine.node 6)::interiorTags F j).map Letter.mark)

def scalarFollowerRead (F : Frame A b g) (j : Fin 4) :=
  let p:=F.spine.node (firstFourSite j)
  let a:=nodes A (F.spine.node 6)
  2*(nodes A p-a)*signedRawProfile g F.u ((interiorTags F j).map Letter.mark++[.hop g])

theorem scalar_columns_scale (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) (j : Fin 4) :
    let p:=F.spine.node (firstFourSite j)
    scalarAcceleratorRead F j=nodalScale F j*oppositeAccelerator F p ∧
    scalarFollowerRead F j=nodalScale F j*oppositeFollower F p := by
  let p:=F.spine.node (firstFourSite j)
  let a:=nodes A (F.spine.node 6)
  let T:=interiorTags F j
  let Δ:=clockProduct (a::T) (nodes A p)
  let E:=oppositeAccelerator F p
  let O:=oppositeFollower F p
  obtain ⟨e,o'⟩:=actual_nodal_signed_pair F o lo ng hd sourceOnly j
  constructor
  · let M:=signedRawProfile g F.u ((a::T).map Letter.mark)
    change 2*g*M=(g^6*Δ)*E
    have h : 2*M=g^5*(Δ*E):=e.symm
    calc
      2*g*M=g*(2*M):=by ring
      _=g*(g^5*(Δ*E)):=congrArg (fun x:K=>g*x) h
      _=_:=by rw [show g^6=g^5*g from pow_succ g 5];ring
  · change 2*(nodes A p-a)*signedRawProfile g F.u (T.map Letter.mark++[.hop g])=(g^6*Δ)*O
    exact o'.symm.trans (by ring)

def scalarIncidenceRow (F : Frame A b g) (j : Fin 4) : Fin 3→K :=
  let p:=F.spine.node (firstFourSite j)
  let v:=F.u/g
  let a:=signedCoefficients v
  let y:=oppositeClock A g p
  let e:=scalarAcceleratorRead F j
  let r:=scalarFollowerRead F j
  let left:=ordinaryTapNumerator F j*(feed v*r-signedCorrection v y*e)
  let right:=ordinaryTapMultiplier F j*(quadraticMark a y*r-integratedStrictMark a y*e)
  ![left,right,y*right]

theorem scalar_row_scale (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) (j : Fin 4) (k : Fin 3) :
    scalarIncidenceRow F j k=nodalScale F j*physicalIncidenceRow F j k := by
  let p:=F.spine.node (firstFourSite j)
  let v:=F.u/g
  let a:=signedCoefficients v
  let y:=oppositeClock A g p
  let scale:=nodalScale F j
  obtain ⟨e,f⟩:=scalar_columns_scale F o lo ng hd sourceOnly j
  have left : feed v*scalarFollowerRead F j-signedCorrection v y*scalarAcceleratorRead F j=
      scale*signedLeft F p := by
    rw [e,f]
    change feed v*(scale*oppositeFollower F p)-signedCorrection v y*(scale*oppositeAccelerator F p)=
      scale*(feed v*oppositeFollower F p-signedCorrection v y*oppositeAccelerator F p)
    ring
  have right : quadraticMark a y*scalarFollowerRead F j-integratedStrictMark a y*scalarAcceleratorRead F j=
      scale*signedRight F p := by
    rw [e,f]
    change quadraticMark a y*(scale*oppositeFollower F p)-integratedStrictMark a y*(scale*oppositeAccelerator F p)=
      scale*(quadraticMark a y*oppositeFollower F p-integratedStrictMark a y*oppositeAccelerator F p)
    ring
  fin_cases k
  · change ordinaryTapNumerator F j*(feed v*scalarFollowerRead F j-signedCorrection v y*scalarAcceleratorRead F j)=
      scale*(ordinaryTapNumerator F j*signedLeft F p)
    rw [left]
    ring
  · change ordinaryTapMultiplier F j*(quadraticMark a y*scalarFollowerRead F j-integratedStrictMark a y*scalarAcceleratorRead F j)=
      scale*(ordinaryTapMultiplier F j*signedRight F p)
    rw [right]
    ring
  · change y*(ordinaryTapMultiplier F j*(quadraticMark a y*scalarFollowerRead F j-integratedStrictMark a y*scalarAcceleratorRead F j))=
      scale*(y*(ordinaryTapMultiplier F j*signedRight F p))
    rw [right]
    ring

theorem actual_scalar_four_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) (pick : Fin 3→Fin 4) :
    incidenceDet (fun r k=>scalarIncidenceRow F (pick r) k)=0 := by
  have eq : (fun r k=>scalarIncidenceRow F (pick r) k)=
      (fun r k=>nodalScale F (pick r)*physicalIncidenceRow F (pick r) k) :=
    funext (fun r=>funext (scalar_row_scale F o lo ng hd sourceOnly (pick r)))
  rw [eq]
  exact actual_four_incidence_minors F o lo ng hd clean sourceOnly opposite (nodalScale F) pick

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
