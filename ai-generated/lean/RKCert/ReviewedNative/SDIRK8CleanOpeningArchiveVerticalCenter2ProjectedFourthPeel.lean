module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2MomentPush
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact first peel of the projected fourth pair. The actual
side inputs are the two unshifted R₂,R₃. Only the proven divisibility
witnesses for R₀,R₁ occur on the right. No field quotient, valuation
pivot or coefficient computation enters. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Projected
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck VerticalCenter2Row0
open _root_.RKResearch.Certified.PolynomialFourColumnGuard
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

def skew (k : Kernels R) (p q : Vectors R) : R :=
  ExteriorPencil.contract (fun i j=>k i j*wedge p q i j)

private theorem push_add (m n : Kernels R) (p : Vectors R) :
    push (addKernel m n) p=fun i=>push m p i+push n p i := by
  funext i
  simp only [push,addKernel,dotFour]
  ring

private theorem pairPush_view (m : Kernels R) (p q : Vectors R) (i j : Fin 4) :
    pairPush m (view p q) i j=wedge (push m p) (push m q) i j := by
  simp only [pairPush,view,wedge,push,dotFour,ExteriorPencil.contract]
  ring

private theorem exterior_view (m k : Kernels R) (p q : Vectors R) :
    exteriorValue m k (view p q)=skew k (push m p) (push m q) := by
  simp only [exteriorValue,pairPush_view,skew]

private theorem polar_first (g : R) (k : Kernels R) (H B : Vectors R) :
    (Y g k (view H B)).a=skew k (push (wordBasis g [none]) H) (push (wordBasis g [none]) B) := by
  simp only [Y,exterior_view]

private theorem polar_second (g : R) (k : Kernels R) (H B : Vectors R) :
    (Y g k (view H B)).b=
      skew k (push (wordBasis g []) H) (push (wordBasis g [none]) B)+
      skew k (push (wordBasis g [none]) H) (push (wordBasis g []) B) := by
  simp only [Y,exteriorPolar,exterior_view,push_add,skew,wedge,ExteriorPencil.contract]
  ring

private theorem skew_self (k : Kernels R) (p : Vectors R) : skew k p p=0 := by
  simp [skew,wedge,ExteriorPencil.contract]
  ring

private theorem right_read (m n : Kernels R) (p : Vectors R) (k : Kernels R) :
    rightCross m n p k=skew k (push m p) (push n p) := by
  simp only [rightCross,skew,mul_comm]

omit [CommRing R] in
private theorem pair_eq (p q : Pair R) (a : p.x=q.x) (b : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

/-- A polynomial identity for the usual right pair, for any two
front entries, before using the raw cofactors or V−2. -/
theorem raw_fourth_polar_formula (g u v x y : R) :
    let k:=reducedFrontWedge g u ![x,y,0,0]
    let Yv:=Y g k (W g v)
    let T:=wordBasis g [none]
    let th:=push T (rearHop g v)
    row0P4 g u v x y=⟨(1-3*g)*Yv.a-g^2*Yv.b-
      skew k th (fun i=>a1 g v*T i 2+2*a2 v*T i 3),Yv.a⟩ := by
  let k:=reducedFrontWedge g u ![x,y,0,0]
  let B:=rearHead g v
  let H:=rearHop g v
  let T:=wordBasis g [none]
  let M:=wordBasis g []
  let L:=wordBasis g [some 0]
  let Z:=Y g k (W g v)
  have f : Z.a=skew k (push T H) (push T B) :=
    polar_first g k H B
  have s : Z.b=skew k (push T H) (push M B) := by
    have e:=polar_second g k H B
    change Z.b=skew k (push M H) (push T B)+skew k (push T H) (push M B) at e
    rw [show push M H=push T B from empty_push_hop g v,skew_self,zero_add] at e
    exact e
  have mh : push M H=push T B:=empty_push_hop g v
  have lh : push L H=fun i=>-2*push T H i+(1-3*g)*push T B i-
      g^2*push M B i-(a1 g v*T i 2+2*a2 v*T i 3) :=
    zero_mark_push_hop g v
  apply pair_eq
  · change rightCross T L H k=(1-3*g)*Z.a-g^2*Z.b-
      skew k (push T H) (fun i=>a1 g v*T i 2+2*a2 v*T i 3)
    rw [right_read,lh,f,s]
    simp only [skew,wedge,ExteriorPencil.contract]
    ring
  · change rightCross T M H k=Z.a
    rw [right_read,mh,f]

private theorem laplace_AB (c : Fin 4→Segre.Col R) :
    ((cofactors c) 0*(c 0).a+(cofactors c) 1*(c 1).a+
      (cofactors c) 2*(c 2).a+(cofactors c) 3*(c 3).a=0) ∧
    ((cofactors c) 0*(c 0).b+(cofactors c) 1*(c 1).b+
      (cofactors c) 2*(c 2).b+(cofactors c) 3*(c 3).b=0) := by
  constructor <;> simp [cofactors,Segre.det] <;> ring

/-- Laplace transfers the two projected polar entries to R₀,R₁.
In particular R₂ and R₃ will not have to be differentiated. -/
theorem projected_fourth_polars (g u v : R) :
    let c:=normalized g u v
    let r:=archiveRawNormalizedR g u v
    let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
    let Z:=Y g k (W g v)
    Z.a=r 0*(c 0).a+r 1*(c 1).a ∧
      Z.b=r 0*(c 0).b+r 1*(c 1).b := by
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
  have split : Y g k (W g v)=
      subColumn (scale (r 2) (Y g (J g u) (W g v)))
        (scale (r 3) (Y g (W g u) (W g v))) := by
    change Y g (subKernel (scaleKernel (r 2) (J g u)) (scaleKernel (r 3) (W g u))) (W g v)=_
    rw [Y_sub_left,Y_scale_left,Y_scale_left]
  have l:=laplace_AB c
  constructor
  · change (Y g k (W g v)).a=r 0*(c 0).a+r 1*(c 1).a
    rw [split]
    have h := l.1
    change r 0*(c 0).a+r 1*(c 1).a+
      r 2*((-(1:R))*(Y g (J g u) (W g v)).a)+r 3*(Y g (W g u) (W g v)).a=0 at h
    simp only [subColumn,scale]
    linear_combination -h
  · change (Y g k (W g v)).b=r 0*(c 0).b+r 1*(c 1).b
    rw [split]
    have h := l.2
    change r 0*(c 0).b+r 1*(c 1).b+
      r 2*((-(1:R))*(Y g (J g u) (W g v)).b)+r 3*(Y g (W g u) (W g v)).b=0 at h
    simp only [subColumn,scale]
    linear_combination -h

/-- The exact quotient witness; no use of division or choice.
At V=2 the correction vector is −12g·T₂+4·T₃. -/
def projectedFourthWitness (g u v h₀ h₁ : R) : Pair R :=
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
  let T:=wordBasis g [none]
  let th:=push T (rearHop g v)
  let z:=h₀*(c 0).a+h₁*(c 1).a
  let y:=h₀*(c 0).b+h₁*(c 1).b
  ⟨(1-3*g)*z-g^2*y-skew k th
    (fun i=>(-2*g*v*(2*v-1))*T i 2+4*(v-1)^2*T i 3),z⟩

/-- The right side explicitly witnesses the V−2 factor in the
projected fourth pair. The hypotheses are literal factor equations
available from the punctured lifting, not merely residue equalities. -/
theorem projected_fourth_exact_peel (g u v h₀ h₁ : R)
    (r₀ : archiveRawNormalizedR g u v 0=(v-2)*h₀)
    (r₁ : archiveRawNormalizedR g u v 1=(v-2)*h₁) :
    let r:=archiveRawNormalizedR g u v
    row0P4 g u v (r 2) (r 3)=archiveScalePair (v-2) (projectedFourthWitness g u v h₀ h₁) := by
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
  let T:=wordBasis g [none]
  let th:=push T (rearHop g v)
  let Z:=Y g k (W g v)
  have f : row0P4 g u v (r 2) (r 3)=⟨(1-3*g)*Z.a-g^2*Z.b-
      skew k th (fun i=>a1 g v*T i 2+2*a2 v*T i 3),Z.a⟩ :=
    raw_fourth_polar_formula g u v (r 2) (r 3)
  obtain ⟨p,q⟩:=projected_fourth_polars g u v
  have qa : Z.a=(v-2)*(h₀*(c 0).a+h₁*(c 1).a) := by
    have e : Z.a=r 0*(c 0).a+r 1*(c 1).a:=p
    have a : r 0=(v-2)*h₀:=r₀
    have b : r 1=(v-2)*h₁:=r₁
    rw [e,a,b]
    ring
  have qb : Z.b=(v-2)*(h₀*(c 0).b+h₁*(c 1).b) := by
    have e : Z.b=r 0*(c 0).b+r 1*(c 1).b:=q
    have a : r 0=(v-2)*h₀:=r₀
    have b : r 1=(v-2)*h₁:=r₁
    rw [e,a,b]
    ring
  have bv₁ : a1 g v=(v-2)*(-2*g*v*(2*v-1)) := by
    unfold a1
    ring
  have bv₂ : 2*a2 v=(v-2)*(4*(v-1)^2) := by
    unfold a2
    ring
  change row0P4 g u v (r 2) (r 3)=_
  rw [f,qa,qb,bv₁,bv₂]
  simp only [projectedFourthWitness,archiveScalePair]
  apply pair_eq
  · simp only [k,T,th,c,r,skew,wedge,ExteriorPencil.contract]
    ring
  · rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Projected
