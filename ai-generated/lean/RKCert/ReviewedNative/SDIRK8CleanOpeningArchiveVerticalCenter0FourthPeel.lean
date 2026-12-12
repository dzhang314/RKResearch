module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedFourthPeel
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedFourthPeel
import Mathlib.Tactic.Ring

@[expose] public section

/-! The second actual center-zero peel is an exact polynomial
factor, not a quadratic coefficient computation. The divided
correction has sign -16g times the e23 polar a coordinate at
V=0; this coordinate multiplied by -16 is already a Laplace
read, so no integer or pivot is required to be invertible. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Peel
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Sparse VerticalCenter2Row0 VerticalCenter2Projected
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

private theorem center_zero_adjusted_taps (g v : R) (T : Kernels R) (i : Fin 4) :
    a1 g v*T i 2+2*a2 v*T i 3=
      2*g*push T (rearHead g v) i+2*push T (rearHop g v) i-
        (2*a0 g v*T i 1+a1 g v*T i 2) := by
  simp [push,dotFour,rearHead,rearHop]
  ring

theorem raw_center_zero_fourth_polar_formula (g u v x y : R) :
    let k:=reducedFrontWedge g u ![x,y,0,0]
    let Z:=Y g k (W g v)
    let T:=wordBasis g [none]
    let H:=push T (rearHop g v)
    row0P4 g u v x y=⟨(1-5*g)*Z.a-g^2*Z.b+
      skew k H (fun i=>2*a0 g v*T i 1+a1 g v*T i 2),Z.a⟩ := by
  let k:=reducedFrontWedge g u ![x,y,0,0]
  let Z:=Y g k (W g v)
  let T:=wordBasis g [none]
  let H:=push T (rearHop g v)
  have z : Z.a=skew k H (push T (rearHead g v)) :=
    polar_first g k (rearHop g v) (rearHead g v)
  have eq : row0P4 g u v x y=⟨(1-3*g)*Z.a-g^2*Z.b-
      skew k H (fun i=>a1 g v*T i 2+2*a2 v*T i 3),Z.a⟩ :=
    raw_fourth_polar_formula g u v x y
  change row0P4 g u v x y=⟨(1-5*g)*Z.a-g^2*Z.b+
      skew k H (fun i=>2*a0 g v*T i 1+a1 g v*T i 2),Z.a⟩
  rw [eq]
  congr 1
  rw [z]
  simp only [skew,ExteriorPencil.contract,wedge,center_zero_adjusted_taps,H]
  ring

def centerZeroFourthCorrection (g u v r₂ r₃ : R) : R :=
  let k:=reducedFrontWedge g u ![r₂,r₃,0,0]
  let T:=wordBasis g [none]
  skew k (push T (rearHop g v))
    (fun i=>(4*g^2*v*(v-1))*T i 1+(-2*g*(2*v-1)*(v-2))*T i 2)

def projectedZeroFourthWitness (g u v h₀ h₁ : R) : Pair R :=
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let z:=h₀*(c 0).a+h₁*(c 1).a
  let y:=h₀*(c 0).b+h₁*(c 1).b
  ⟨(1-5*g)*z-g^2*y+centerZeroFourthCorrection g u v (r 2) (r 3),z⟩

/-- The literal moving V factor; use actual principal factors of
R₀ and R₁, not a numerical equality after reduction. -/
theorem projected_zero_fourth_exact_peel (g u v h₀ h₁ : R)
    (r₀ : archiveRawNormalizedR g u v 0=v*h₀)
    (r₁ : archiveRawNormalizedR g u v 1=v*h₁) :
    let r:=archiveRawNormalizedR g u v
    row0P4 g u v (r 2) (r 3)=archiveScalePair v (projectedZeroFourthWitness g u v h₀ h₁) := by
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
  let T:=wordBasis g [none]
  let H:=push T (rearHop g v)
  let Z:=Y g k (W g v)
  have f : row0P4 g u v (r 2) (r 3)=⟨(1-5*g)*Z.a-g^2*Z.b+
      skew k H (fun i=>2*a0 g v*T i 1+a1 g v*T i 2),Z.a⟩ :=
    raw_center_zero_fourth_polar_formula g u v (r 2) (r 3)
  obtain ⟨qa,qb⟩:=projected_fourth_polars g u v
  have za : Z.a=v*(h₀*(c 0).a+h₁*(c 1).a) := by
    change Z.a=r 0*(c 0).a+r 1*(c 1).a at qa
    have h0 : r 0=v*h₀:=r₀
    have h1 : r 1=v*h₁:=r₁
    rw [qa,h0,h1]
    ring
  have zb : Z.b=v*(h₀*(c 0).b+h₁*(c 1).b) := by
    change Z.b=r 0*(c 0).b+r 1*(c 1).b at qb
    have h0 : r 0=v*h₀:=r₀
    have h1 : r 1=v*h₁:=r₁
    rw [qb,h0,h1]
    ring
  have b0 : 2*a0 g v=v*(4*g^2*v*(v-1)) := by unfold a0; ring
  have b1 : a1 g v=v*(-2*g*(2*v-1)*(v-2)) := by unfold a1; ring
  change row0P4 g u v (r 2) (r 3)=_
  rw [f,za,zb]
  simp only [projectedZeroFourthWitness,archiveScalePair,centerZeroFourthCorrection,b0,b1]
  congr 1
  simp only [skew,ExteriorPencil.contract,wedge,k,T,H]
  ring

theorem center_zero_divided_correction_read (g u r₂ r₃ : R) :
    let k:=reducedFrontWedge g u ![r₂,r₃,0,0]
    centerZeroFourthCorrection g u (0:R) r₂ r₃=-(16*g)*(Y g k e23).a := by
  let k:=reducedFrontWedge g u ![r₂,r₃,0,0]
  let T:=wordBasis g [none]
  have h2 : push T (![0,0,1,0]:Vectors R)=(fun i=>T i 2) := by
    funext i
    simp [push,dotFour]
  have h3 : push T (![0,0,0,1]:Vectors R)=(fun i=>T i 3) := by
    funext i
    simp [push,dotFour]
  have z : (Y g k e23).a=skew k (fun i=>T i 2) (fun i=>T i 3) := by
    have e:=polar_first g k (![0,0,1,0]:Vectors R) (![0,0,0,1]:Vectors R)
    change (Y g k e23).a=skew k (push T ![0,0,1,0]) (push T ![0,0,0,1]) at e
    rwa [h2,h3] at e
  have H : push T (rearHop g (0:R))=(fun i=>4*g*T i 2-4*T i 3) := by
    funext i
    simp [push,dotFour,rearHop,a0,a1,a2]
    ring
  have Q : (fun i=>(4*g^2*(0:R)*(0-1))*T i 1+(-2*g*(2*0-1)*(0-2))*T i 2)=
      (fun i=>(-4*g)*T i 2) := by
    funext i
    ring
  change skew k (push T (rearHop g (0:R)))
    (fun i=>(4*g^2*(0:R)*(0-1))*T i 1+(-2*g*(2*0-1)*(0-2))*T i 2)=_
  rw [H,Q,z]
  simp only [skew,ExteriorPencil.contract,wedge]
  ring

/-- Exact Laplace evaluated at literal zero in the current ring.
The two raw zeros can be obtained either at the characteristic-zero
lift or by mapping those zeros to residue; the ring need not be a
domain and this statement does not cancel 16. -/
theorem center_zero_actual_divided_correction_zero (g u : R)
    (z0 : archiveRawNormalizedR g u (0:R) 0=0)
    (z1 : archiveRawNormalizedR g u (0:R) 1=0) :
    let r:=archiveRawNormalizedR g u (0:R)
    centerZeroFourthCorrection g u (0:R) (r 2) (r 3)=0 := by
  let r:=archiveRawNormalizedR g u (0:R)
  let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
  have e : (Y g k (W g (0:R))).a=0 := by
    have h:=(projected_fourth_polars g u (0:R)).1
    simpa only [z0,z1,zero_mul,add_zero] using h
  calc
    _=-(16*g)*(Y g k e23).a := center_zero_divided_correction_read g u (r 2) (r 3)
    _=g*(Y g k (W g (0:R))).a := by
      rw [W_center_zero,Y_scale_right]
      simp only [scale]
      ring
    _=_ := by rw [e,mul_zero]

theorem center_zero_fourth_witness_at_center (g u h₀ h₁ : R)
    (z0 : archiveRawNormalizedR g u (0:R) 0=0)
    (z1 : archiveRawNormalizedR g u (0:R) 1=0) :
    let c:=normalized g u (0:R)
    let z:=h₀*(c 0).a+h₁*(c 1).a
    let y:=h₀*(c 0).b+h₁*(c 1).b
    projectedZeroFourthWitness g u (0:R) h₀ h₁=⟨(1-5*g)*z-g^2*y,z⟩ := by
  have h:=center_zero_actual_divided_correction_zero g u z0 z1
  dsimp only at h ⊢
  simp only [projectedZeroFourthWitness,h,add_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Peel
