module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockWedge
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! One weighted sparse W scalar in the oriented literal clock
model. Reuses the audited a read and computes a single mixed
polar rather than separate b/c entries. No derivative determinant
or ordinary incidence head is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Coefficients VerticalCenter2Cross NormalizedTable
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

variable {R : Type*} [CommRing R]

private def mixEntry (n t : Kernels R) (i j k l : Fin 4) : R :=
  n i k*t j l+t i k*n j l-(n i l*t j k+t i l*n j k)

private def threeRead (g : R) (p : Kernels R) : R :=
  p 0 2*(96*g^3)+p 0 3*(-16*g^2)+p 1 2*(16*g^2)

private theorem polar_sparse (g : R) (n t k : Kernels R) :
    exteriorPolar n t k (rearWCore g)=
      ExteriorPencil.contract (fun i j=>k i j*threeRead g (mixEntry n t i j)) := by
  have core (d : Kernels R) (i j : Fin 4) :
      pairPush d (rearWCore g) i j=
        threeRead g (fun a b=>wedge (d i) (d j) a b) := by
    simp [pairPush,ExteriorPencil.contract,threeRead,rearWCore]
  have row (i j : Fin 4) :
      threeRead g (fun a b=>wedge (addKernel n t i) (addKernel n t j) a b)-
        threeRead g (fun a b=>wedge (n i) (n j) a b)-
        threeRead g (fun a b=>wedge (t i) (t j) a b)=threeRead g (mixEntry n t i j) := by
    simp only [threeRead,wedge,addKernel,mixEntry]
    ring
  calc
    _=ExteriorPencil.contract (fun i j=>k i j*(
        threeRead g (fun a b=>wedge (addKernel n t i) (addKernel n t j) a b)-
          threeRead g (fun a b=>wedge (n i) (n j) a b)-
          threeRead g (fun a b=>wedge (t i) (t j) a b))) := by
      simp only [exteriorPolar,exteriorValue,ExteriorPencil.contract,core]
      ring
    _=_ := by simp only [row]

private def weightedBasis (g : R) (q : Fin 3→R) : Kernels R :=
  subKernel (scaleKernel (q 0) (wordBasis g [some 0]))
    (scaleKernel (q 1) (wordBasis g []))

private theorem weighted_polar (g : R) (k : Kernels R) (q : Fin 3→R) :
    contractCross (Y g k (rearWCore g)) q=
      (Y g k (rearWCore g)).a*q 2+
        exteriorPolar (weightedBasis g q) (wordBasis g [none]) k (rearWCore g) := by
  let t:=wordBasis g [none]
  let m:=wordBasis g []
  let l:=wordBasis g [some 0]
  let n:=weightedBasis g q
  have row (i j : Fin 4) :
      threeRead g (mixEntry n t i j)=
        q 0*threeRead g (mixEntry l t i j)-q 1*threeRead g (mixEntry m t i j) := by
    simp only [threeRead,mixEntry,n,l,m,weightedBasis,subKernel,scaleKernel]
    ring
  change exteriorValue t k (rearWCore g)*q 2-exteriorPolar m t k (rearWCore g)*q 1+
    exteriorPolar l t k (rearWCore g)*q 0=
    exteriorValue t k (rearWCore g)*q 2+exteriorPolar n t k (rearWCore g)
  simp only [polar_sparse,row,ExteriorPencil.contract]
  ring

private def weightedConstE (v : ℤ) : Expr := .atom [v]

private def weightedMonoE (v : ℤ) (k : ℕ) : Expr :=
  .atom (IntegerPolyRootReplay.shift [v] k)

private theorem weighted_read_mono (g : R) (v : ℤ) (k : ℕ) :
    Packing.read g (weightedMonoE v k)=(v:R)*g^k := by
  rw [weightedMonoE,Packing.read,IntegerPolyRootReplay.eval_shift]
  simp [IntegerPolyRootReplay.eval,mul_comm]

private def massE (i j : Fin 4) : Expr :=
  weightedConstE (mass (i.val+j.val+1):ℤ)

private def zeroMarkE (i j : Fin 4) : Expr :=
  weightedConstE (((i.val+1)*mass (i.val+1+j.val+1):ℕ):ℤ)

private theorem read_mass (g : R) (i j : Fin 4) :
    Packing.read g (massE i j)=wordBasis g [] i j := by
  change Packing.read g (massE i j)=(mass (i.val+j.val+1):R)
  simp only [massE,weightedConstE,Packing.read,IntegerPolyRootReplay.eval,Int.cast_natCast,mul_zero,add_zero]

private theorem read_zero_mark (g : R) (i j : Fin 4) :
    Packing.read g (zeroMarkE i j)=wordBasis g [some 0] i j := by
  change Packing.read g (zeroMarkE i j)=
    ((i.val+1:ℕ):R)*1*(mass (i.val+1+j.val+1):R)-0*(mass (i.val+j.val+1):R)
  simp only [zeroMarkE,weightedConstE,Packing.read,IntegerPolyRootReplay.eval,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    mul_zero,add_zero,mul_one,zero_mul,sub_zero]

private def weightE (i : Fin 3) : Expr :=
  .atom (smallCoeffs (IntegerPolyRootReplay.add (wedgeQuotient i).1
    (IntegerPolyRootReplay.scale 558 (wedgeQuotient i).2)))

private theorem read_weight (f : PointField→+*R) (g : R) (i : Fin 3) :
    Packing.read g (weightE i)=clockWedgeQ (f.comp orientedBase) g i := by
  rw [weightE,Packing.read,eval_small_coeffs f,IntegerPolyRootReplay.eval_add,
    IntegerPolyRootReplay.eval_scale]
  simp only [clockWedgeQ,semRead,RingHom.comp_apply,oriented_base_sqrt,map_ofNat,Int.cast_ofNat]

private def weightedBasisE (i j : Fin 4) : Expr :=
  weightE 0⊠zeroMarkE i j ⊟ weightE 1⊠massE i j

private theorem read_weighted_basis (f : PointField→+*R) (g : R) (i j : Fin 4) :
    Packing.read g (weightedBasisE i j)=weightedBasis g (clockWedgeQ (f.comp orientedBase) g) i j := by
  simp only [weightedBasisE,Packing.read,read_weight f,read_zero_mark,read_mass,
    weightedBasis,subKernel,scaleKernel]

private def mixE (i j k l : Fin 4) : Expr :=
  (weightedBasisE i k⊠literalClockHopExpr j l ⊞ literalClockHopExpr i k⊠weightedBasisE j l) ⊟
    (weightedBasisE i l⊠literalClockHopExpr j k ⊞ literalClockHopExpr i l⊠weightedBasisE j k)

private theorem read_mix (f : PointField→+*R) (g : R) (i j k l : Fin 4) :
    Packing.read g (mixE i j k l)=
      mixEntry (weightedBasis g (clockWedgeQ (f.comp orientedBase) g))
        (wordBasis g [none]) i j k l := by
  simp only [mixE,Packing.read,read_weighted_basis f,read_literal_clock_hop,mixEntry]

private def weightedContractE (p : Fin 4→Fin 4→Expr) : Expr :=
  p 0 1⊞p 0 2⊞p 0 3⊞p 1 2⊞p 1 3⊞p 2 3

private theorem weighted_read_contract (g : R) (p : Fin 4→Fin 4→Expr) :
    Packing.read g (weightedContractE p)=ExteriorPencil.contract (fun i j=>Packing.read g (p i j)) := rfl

private def polarE : Expr :=
  weightedContractE (fun i j=>literalClockProjectedKernelExpr i j⊠(
    mixE i j 0 2⊠weightedMonoE 96 3 ⊞
    mixE i j 0 3⊠weightedMonoE (-16) 2 ⊞
    mixE i j 1 2⊠weightedMonoE 16 2))

private def weightedScalarE : Expr :=
  .atom [507,467,421] ⊠ (.atom projectedWACoeffs⊠weightE 2 ⊞ polarE)

/-- The literal weighted compact value. It is not yet the total
derivative along the Hasse curve. -/
noncomputable def orientedWeightedW (f : PointField→+*R) (a : R) : R :=
  let r:=archiveRawNormalizedR a (559:R) (2:R)
  let k:=projectedWKernel a (559:R) (r 2) (r 3)
  r 2*contractCross (Y a k (rearWCore a)) (clockWedgeQ (f.comp orientedBase) a)

private theorem read_weighted_scalar (f : PointField→+*R) (a : R)
    (clean : (559:R)^2=1+2*559) (root : centerTwoCubic (559:R) a=0) :
    Packing.read a weightedScalarE=orientedWeightedW f a := by
  let r:=archiveRawNormalizedR a (559:R) (2:R)
  let k:=projectedWKernel a (559:R) (r 2) (r 3)
  let q:=clockWedgeQ (f.comp orientedBase) a
  have r₂ : IntegerPolyRootReplay.eval [507,467,421] a=r 2 :=
    (literal_clock_raw_R23 f a root).1.symm
  have pA : projectedWValueA a (559:R) (r 2) (r 3)=IntegerPolyRootReplay.eval projectedWACoeffs a :=
    (actual_projected_W_coeff_a a (559:R) clean root).symm.trans
      (actual_projected_W_a_carry f a clean root)
  have aRead : IntegerPolyRootReplay.eval projectedWACoeffs a=(Y a k (rearWCore a)).a :=
    pA.symm.trans (projected_W_value_a_exact a (559:R) (r 2) (r 3))
  have front (i j : Fin 4) : Packing.read a (literalClockProjectedKernelExpr i j)=k i j :=
    read_literal_clock_projected_kernel f a root i j
  have pol : Packing.read a polarE=
      exteriorPolar (weightedBasis a q) (wordBasis a [none]) k (rearWCore a) := by
    rw [polar_sparse,polarE,weighted_read_contract]
    simp only [Packing.read,front,read_mix f,weighted_read_mono,Int.cast_neg,Int.cast_ofNat,threeRead,q]
  change Packing.read a weightedScalarE=r 2*contractCross (Y a k (rearWCore a)) q
  rw [weighted_polar]
  simp only [weightedScalarE,Packing.read,r₂,aRead,read_weight f,pol,q]

def orientedWeightedWCoeffs : ZP := [731,822,670]

private theorem weighted_check :
    checkLiteralClockCarry weightedScalarE 23 orientedWeightedWCoeffs=true := by decide

theorem oriented_weighted_W_read (f : PointField→+*R) (a : R)
    (clean : (559:R)^2=1+2*559) (root : centerTwoCubic (559:R) a=0) :
    orientedWeightedW f a=IntegerPolyRootReplay.eval orientedWeightedWCoeffs a :=
  (read_weighted_scalar f a clean root).symm.trans
    (read_checked_literal_clock f a root weighted_check)

private def weightedInverseE : Expr := .atom [405,484,481] ⊠ .atom orientedWeightedWCoeffs

private theorem inverse_check : checkLiteralClockCarry weightedInverseE 2 [1]=true := by decide

theorem oriented_weighted_W_unit (f : PointField→+*R) (a : R)
    (clean : (559:R)^2=1+2*559) (root : centerTwoCubic (559:R) a=0) :
    IsUnit (orientedWeightedW f a) := by
  rw [oriented_weighted_W_read f a clean root]
  refine isUnit_iff_exists_inv'.mpr ⟨IntegerPolyRootReplay.eval [405,484,481] a,?_⟩
  have ok:=read_checked_literal_clock f a root inverse_check
  change IntegerPolyRootReplay.eval [405,484,481] a*IntegerPolyRootReplay.eval orientedWeightedWCoeffs a=
    IntegerPolyRootReplay.eval [1] a at ok
  simpa only [IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero] using ok

/-- The signed scaled compact value is a unit at the guarded
oriented point. No identification with the actual path coefficient
is used in this endpoint. -/
theorem oriented_scaled_weighted_W_unit {F : Type*} [Field F]
    (f : PointField→+*F) (a : F) (ng : a≠0)
    (clean : (559:F)^2=1+2*559) (root : centerTwoCubic (559:F) a=0) :
    IsUnit ((centerTwoPoly (559:F)).derivative.eval a*clockWedgeScale a*orientedWeightedW f a) := by
  have dc : IsUnit ((centerTwoPoly (559:F)).derivative.eval a) :=
    isUnit_iff_ne_zero.mpr (center_two_cubic_simple f a root)
  have aUnit : IsUnit a := isUnit_iff_ne_zero.mpr ng
  have hex : IsUnit (64:PointField) := isUnit_iff_exists_inv.mpr ⟨145,by decide⟩
  have h64 : IsUnit (64:F) := by simpa only [map_ofNat] using hex.map f
  have α : IsUnit (clockWedgeScale a) := by
    unfold clockWedgeScale
    exact ((h64.mul (aUnit.pow 4)).pow 2).neg
  exact (dc.mul α).mul (oriented_weighted_W_unit f a clean root)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
