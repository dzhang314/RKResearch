module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveEvaluation
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCofactorScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The normalized exterior cofactors determine the same six
homogeneous clocks. The two middle clocks lose just the visible
g*rearGuard factors; the fifth pair has exactly its old signs.
No cofactor or pencil entry is inverted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
open SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil
open FrontSlot NormalizedColumns ConstantColumns Polynomial
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R : Type*} [CommRing R]

def homogeneousForms (g x n d : R) : Bool→Vectors R
  | false=>rearHop g x
  | true=>fun i=>d*rearClock g x i-n*rearHead g x i

/-- The same shifted exterior identity is homogeneous in the
two pair coordinates, including when both coordinates vanish. -/
theorem homogeneous_shifted_exterior (g x r0 r1 : R) :
    let n:=g*rearGuard x*r1+cut g x*r0
    view (homogeneousForms g x n r0 false) (homogeneousForms g x n r0 true)=
      scaleKernel (g*rearGuard x)
        (subKernel (scaleKernel r0 (J g x)) (scaleKernel r1 (W g x))) := by
  funext i j
  have e:=congrFun (congrFun (shifted_exterior g x 0) i) j
  simp only [shiftedForms,add_zero,subKernel,scaleKernel,zero_mul,sub_zero,view,wedge] at e
  simp only [homogeneousForms,view,wedge,scaleKernel,subKernel,W]
  linear_combination r0*e

private theorem exact_slot_table (g u v : R) (w : List (Option R)) (budget : w.length≤1) (i j : Fin 3) :
    archiveCells g u v w i j=entry (wordBasis g w) (frontForm g u j) (frontForm g v i) := by
  have h : slotRead g u w j=fun k=>dotFour (frontForm g u j) (fun l=>wordBasis g w l k) :=
    funext (front_slot_read g u w j)
  obtain ⟨h0,h1,h2⟩:=archive_rear_slots g u v w budget j
  rw [h] at h0 h1 h2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem cofactor_table_homogeneous (g u v : R) (q : Fin 4→R) (w : List (Option R))
    (budget : w.length≤1) :
    archiveCofactorTable g u v q w=
      pairTable (wordBasis g w) (homogeneousForms g u (q 1) (q 0))
        (homogeneousForms g v (q 2) (q 0)) := by
  funext i j
  cases i <;> cases j <;>
    simp only [archiveCofactorTable,archivePairedShift,exact_slot_table g u v w budget,
      pairTable,homogeneousForms,frontForm,entry,dotFour] <;> ring

def leftPush (m : Kernels R) (f : Vectors R) : Vectors R :=
  fun j=>dotFour f (fun i=>m i j)

def leftCross (t m : Kernels R) (f : Vectors R) (w : Kernels R) : R :=
  contract (fun i j=>wedge (leftPush t f) (leftPush m f) i j*w i j)

def rightCross (t m : Kernels R) (p : Vectors R) (w : Kernels R) : R :=
  contract (fun i j=>wedge (push t p) (push m p) i j*w i j)

private theorem cross_vectors (a b p q : Vectors R) :
    dotFour p a*dotFour q b-dotFour q a*dotFour p b=
      contract (fun i j=>wedge a b i j*wedge p q i j) := by
  unfold dotFour contract wedge
  ring

private theorem entry_as_push (m : Kernels R) (f p : Vectors R) :
    entry m f p=dotFour f (push m p) := by
  simp only [entry,push,dotFour]
  ring

theorem rowCross_pair_forms (t m : Kernels R) (f p : Bool→Vectors R) :
    rowCross (pairTable t f p) (pairTable m f p)=
      leftCross t m (f false) (view (p false) (p true)) := by
  exact cross_vectors (leftPush t (f false)) (leftPush m (f false)) (p false) (p true)

theorem colCross_pair_forms (t m : Kernels R) (f p : Bool→Vectors R) :
    colCross (pairTable t f p) (pairTable m f p)=
      rightCross t m (p false) (view (f false) (f true)) := by
  simp only [colCross,pairTable,entry_as_push,rightCross,view]
  exact cross_vectors (push t (p false)) (push m (p false)) (f false) (f true)

private theorem leftCross_scale (t m : Kernels R) (f : Vectors R) (w : Kernels R) (h : R) :
    leftCross t m f (scaleKernel h w)=h*leftCross t m f w := by
  simp only [leftCross,contract,scaleKernel]
  ring

private theorem rightCross_scale (t m : Kernels R) (p : Vectors R) (w : Kernels R) (h : R) :
    rightCross t m p (scaleKernel h w)=h*rightCross t m p w := by
  simp only [rightCross,contract,scaleKernel]
  ring

def reducedCofactors (g u v : R) (r : Fin 4→R) : Fin 4→R :=
  undo (cut g u) (cut g v) (residualCofactors g (rearGuard u) (rearGuard v) r)

def reducedFrontWedge (g u : R) (r : Fin 4→R) : Kernels R :=
  subKernel (scaleKernel (r 0) (J g u)) (scaleKernel (r 1) (W g u))

def reducedRearWedge (g v : R) (r : Fin 4→R) : Kernels R :=
  subKernel (scaleKernel (r 0) (J g v)) (scaleKernel (r 2) (W g v))

theorem reduced_front_exterior (g u v : R) (r : Fin 4→R) :
    let q:=reducedCofactors g u v r
    let F:=homogeneousForms g u (q 1) (q 0)
    view (F false) (F true)=scaleKernel (g*rearGuard u) (reducedFrontWedge g u r) := by
  exact homogeneous_shifted_exterior g u (r 0) (r 1)

theorem reduced_rear_exterior (g u v : R) (r : Fin 4→R) :
    let q:=reducedCofactors g u v r
    let F:=homogeneousForms g v (q 2) (q 0)
    view (F false) (F true)=scaleKernel (g*rearGuard v) (reducedRearWedge g v r) := by
  exact homogeneous_shifted_exterior g v (r 0) (r 2)

def reducedLeftRead (g u v : R) (r : Fin 4→R) (w : List (Option R)) : R :=
  leftCross (wordBasis g [none]) (wordBasis g w) (rearHop g u) (reducedRearWedge g v r)

def reducedRightRead (g u v : R) (r : Fin 4→R) (w : List (Option R)) : R :=
  rightCross (wordBasis g [none]) (wordBasis g w) (rearHop g v) (reducedFrontWedge g u r)

theorem cofactor_rowCross_reduced (g u v : R) (r : Fin 4→R) (w : List (Option R))
    (budget : w.length≤1) :
    rowCross (archiveCofactorTable g u v (reducedCofactors g u v r) [none])
      (archiveCofactorTable g u v (reducedCofactors g u v r) w)=
        (g*rearGuard v)*reducedLeftRead g u v r w := by
  rw [cofactor_table_homogeneous g u v _ [none] (by change (1:ℕ)≤1; decide),
    cofactor_table_homogeneous g u v _ w budget,rowCross_pair_forms]
  rw [reduced_rear_exterior g u v r]
  exact leftCross_scale _ _ _ _ _

theorem cofactor_colCross_reduced (g u v : R) (r : Fin 4→R) (w : List (Option R))
    (budget : w.length≤1) :
    colCross (archiveCofactorTable g u v (reducedCofactors g u v r) [none])
      (archiveCofactorTable g u v (reducedCofactors g u v r) w)=
        (g*rearGuard u)*reducedRightRead g u v r w := by
  rw [cofactor_table_homogeneous g u v _ [none] (by change (1:ℕ)≤1; decide),
    cofactor_table_homogeneous g u v _ w budget,colCross_pair_forms]
  rw [reduced_front_exterior g u v r]
  exact rightCross_scale _ _ _ _ _

def reducedMiddle (g u v : R) (r : Fin 4→R) : Bool→Pair R
  | true=>⟨reducedLeftRead g u v r [some 0],reducedLeftRead g u v r []⟩
  | false=>⟨reducedRightRead g u v r [some 0],reducedRightRead g u v r []⟩

theorem cofactor_middle_reduced (g u v : R) (r : Fin 4→R) (front : Bool) :
    archiveCofactorMiddle g u v (reducedCofactors g u v r) front=
      archiveScalePair (if front then g*rearGuard v else g*rearGuard u) (reducedMiddle g u v r front) := by
  cases front
  · simp [archiveCofactorMiddle,reducedMiddle,archiveScalePair,
      cofactor_colCross_reduced g u v r [some 0] (by change (1:ℕ)≤1; decide),
      cofactor_colCross_reduced g u v r [] (by change (0:ℕ)≤1; decide)]
  · simp [archiveCofactorMiddle,reducedMiddle,archiveScalePair,
      cofactor_rowCross_reduced g u v r [some 0] (by change (1:ℕ)≤1; decide),
      cofactor_rowCross_reduced g u v r [] (by change (0:ℕ)≤1; decide)]

def reducedFifthPair (g u v : R) (r : Fin 4→R) : Pair R :=
  let q:=reducedCofactors g u v r
  let f:=homogeneousForms g u (q 1) (q 0)
  let T:=wordBasis g [none]
  ⟨entry T (f true) (rearHop g v),q 0*entry T (f false) (rearHop g v)⟩

theorem cofactor_fifth_reduced (g u v : R) (r : Fin 4→R) :
    archiveCofactorFifth g u v (reducedCofactors g u v r)=reducedFifthPair g u v r := by
  simp only [archiveCofactorFifth,cofactor_table_homogeneous g u v (reducedCofactors g u v r) [none] (by change (1:ℕ)≤1; decide),
    reducedFifthPair,pairTable,homogeneousForms]

def reducedClockDeck (g u v : R) (r : Fin 4→R) : Fin 6→Pair R :=
  let q:=reducedCofactors g u v r
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,⟨q 1,q 0⟩,
    reducedMiddle g u v r true,reducedMiddle g u v r false,⟨q 0-q 2,q 0⟩]

def reducedClockScale (g u v : R) : Fin 6→R :=
  ![1,1,1,g*rearGuard v,g*rearGuard u,1]

theorem cofactor_deck_reduced (g u v : R) (r : Fin 4→R) :
    archiveCofactorDeck g u v (reducedCofactors g u v r)=
      fun j=>archiveScalePair (reducedClockScale g u v j) (reducedClockDeck g u v r j) := by
  funext j
  fin_cases j
  · simp [archiveCofactorDeck,reducedClockDeck,reducedClockScale,archiveScalePair]
  · simp [archiveCofactorDeck,reducedClockDeck,reducedClockScale,archiveScalePair]
  · simp [archiveCofactorDeck,reducedClockDeck,reducedClockScale,archiveScalePair]
  · exact cofactor_middle_reduced g u v r true
  · exact cofactor_middle_reduced g u v r false
  · simp [archiveCofactorDeck,reducedClockDeck,reducedClockScale,archiveScalePair]

variable {S : Type*} [CommRing S]

/-- The exact two coefficient shifts of the already-paid normalized
cofactors, evaluated without a field quotient. -/
noncomputable def normalizedREval (f : R→+*S) (g : S) (u v : R) (i : Fin 4) : S :=
  eval₂ f g (shiftedWitness (normalized (X:R[X]) (C u) (C v)) i)

theorem normalized_quotient_eval (f : R→+*S) (g : S) (u v : R) (i : Fin 4) :
    eval₂ f g (polynomialQuotient u v i)=
      reducedCofactors g (f u) (f v) (normalizedREval f g u v) i := by
  let φ:=eval₂RingHom f g
  have hX : φ X=g:=by simp [φ]
  have hC (x : R) : φ (C x)=f x:=by simp [φ]
  have hR (j : Fin 4) : φ (shiftedWitness (normalized (X:R[X]) (C u) (C v)) j)=
      normalizedREval f g u v j:=rfl
  change φ (polynomialQuotient u v i)=_
  fin_cases i <;> simp [polynomialQuotient,reducedCofactors,undo,residualCofactors,cut,rearGuard,hX,hC,hR,map_ofNat]

variable {K : Type*} [Field K]

theorem archive_primitive_reduced (f : R→+*K) (g : K) (u v : R)
    (guard : ratioGuard g (f u) (f v)≠0) :
    archivePrimitiveCofactors g (f u) (f v)=reducedCofactors g (f u) (f v) (normalizedREval f g u v) := by
  funext i
  rw [archive_primitive_eq_eval f g u v guard i,normalized_quotient_eval]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.ReducedDeck
