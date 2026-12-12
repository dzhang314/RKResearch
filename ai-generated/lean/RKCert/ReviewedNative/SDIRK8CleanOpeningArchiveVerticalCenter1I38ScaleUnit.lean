module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaleData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaledCandidate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01ResidueRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01UnitRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A tiny oriented unit certificate for the supplied witness
scale d. This does not identify d with the gate derivative. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open IntegerPolyRootReplay
open RKResearch.Certified.CubicCubicQuadraticReplay (v2 v3)
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (center_one_candidate_scale_inverse)

variable {R : Type*} [CommRing R]

def i38OpeningProject (p : A01Opening) : ℤ := p.1+559*p.2

def i38ScaledMonicCubic : ZP := [849,677,798,1]

private theorem i38_opening_project_cast (p : A01Opening) (c : ℤ)
    (hp : (1031:R)=0) (h : (i38OpeningProject p-c)%1031=0) :
    a01OpeningRead (559:R) p=(c:R) := by
  have h' : ((1031:ℤ):R)=0 := by simpa only [Int.cast_ofNat] using hp
  have z : ((i38OpeningProject p-c:ℤ):R)=0 := by
    rw [←SmallResidue.cast_emod _ _ h',h,Int.cast_zero]
  simp only [i38OpeningProject,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat] at z
  change (p.1:R)+(559:R)*(p.2:R)=(c:R)
  exact sub_eq_zero.mp z

theorem i38_six_oriented_read (x : R) (p : A01Six) (a b c : ℤ) (hp : (1031:R)=0)
    (ha : (i38OpeningProject p.1-a)%1031=0)
    (hb : (i38OpeningProject p.2.1-b)%1031=0)
    (hc : (i38OpeningProject p.2.2-c)%1031=0) :
    a01SixRead x (559:R) p=IntegerPolyRootReplay.eval [a,b,c] x := by
  simp only [a01SixRead,v3,i38_opening_project_cast _ _ hp ha,
    i38_opening_project_cast _ _ hp hb,i38_opening_project_cast _ _ hp hc,
    IntegerPolyRootReplay.eval,mul_zero,add_zero]
  ring

private theorem i38_cubic_orientation_check :
    (i38OpeningProject a01SixReduction.1-(-849))%1031=0 ∧
    (i38OpeningProject a01SixReduction.2.1-(-677))%1031=0 ∧
    (i38OpeningProject a01SixReduction.2.2-(-798))%1031=0 := by
  refine ⟨?_,?_,?_⟩ <;> decide

theorem center_one_i38_scaled_monic_root (a : R) (hp : (1031:R)=0)
    (root : centerOneCubic (559:R) a=0) :
    IntegerPolyRootReplay.eval i38ScaledMonicCubic ((1470:R)*a)=0 := by
  let x:=(1470:R)*a
  obtain ⟨ha,hb,hc⟩:=i38_cubic_orientation_check
  have e : x^3=IntegerPolyRootReplay.eval [-849,-677,-798] x :=
    (a01_scaled_cubic a (559:R) root).trans
      (i38_six_oriented_read x a01SixReduction (-849) (-677) (-798) hp ha hb hc)
  change IntegerPolyRootReplay.eval i38ScaledMonicCubic x=0
  simp only [i38ScaledMonicCubic,IntegerPolyRootReplay.eval,Int.cast_neg,Int.cast_ofNat,
    Int.cast_one,mul_zero,add_zero,mul_one] at e ⊢
  linear_combination e

private theorem i38_scale_orientation_check :
    (i38OpeningProject centerOneI38ScaleCandidate.numerator.1-909)%1031=0 ∧
    (i38OpeningProject centerOneI38ScaleCandidate.numerator.2.1-414)%1031=0 ∧
    (i38OpeningProject centerOneI38ScaleCandidate.numerator.2.2-342)%1031=0 := by
  refine ⟨?_,?_,?_⟩ <;> decide

private def scaleCheckExpr : Packing.Expr :=
  .plus (.times (.atom centerOneI38ScaleResidue) (.atom centerOneI38ScaleMultiplier))
    (.times (.atom i38ScaledMonicCubic) (.atom centerOneI38ScaleCubicMultiplier))

private theorem i38_scale_bezout_check :
    SmallResidue.compute 1031 i38ScaledMonicCubic 3 scaleCheckExpr=[1] := by decide

private theorem i38_scale_residue_live [Nontrivial R] (x : R) (hp : (1031:R)=0)
    (root : IntegerPolyRootReplay.eval i38ScaledMonicCubic x=0) :
    IntegerPolyRootReplay.eval centerOneI38ScaleResidue x≠0 := by
  have h' : ((1031:ℤ):R)=0 := by simpa only [Int.cast_ofNat] using hp
  have h:=SmallResidue.correct (1031:ℤ) h' root 3 scaleCheckExpr
  rw [i38_scale_bezout_check] at h
  intro dead
  have e : (1:R)=IntegerPolyRootReplay.eval centerOneI38ScaleResidue x*
      IntegerPolyRootReplay.eval centerOneI38ScaleMultiplier x+
      IntegerPolyRootReplay.eval i38ScaledMonicCubic x*
      IntegerPolyRootReplay.eval centerOneI38ScaleCubicMultiplier x := by
    simpa only [scaleCheckExpr,Packing.read,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,
      add_zero] using h
  rw [dead,root,zero_mul,zero_mul,add_zero] at e
  exact one_ne_zero e

noncomputable def centerOneI38ScaleRead (a u w : R) : R :=
  a01UnitRead a u w centerOneI38ScaleCandidate

theorem center_one_i38_1470_inverse [IsLocalRing R]
    (hp : (1031:IsLocalRing.ResidueField R)=0) :
    ∃ w : R,w*(1470:R)=1 := by
  apply center_one_candidate_scale_inverse
  rw [map_ofNat]
  exact (a01_residue_scale_unit hp).ne_zero

theorem center_one_i38_scale_nonzero_residue [IsLocalRing R] (a u w : R)
    (cubic : centerOneCubic u a=0) (inverse : w*(1470:R)=1)
    (hp : (1031:IsLocalRing.ResidueField R)=0) (orient : IsLocalRing.residue R u=559) :
    IsLocalRing.residue R (centerOneI38ScaleRead a u w)≠0 := by
  let ρ:=IsLocalRing.residue R
  have ou : ρ u=559 := orient
  let x:=(1470:IsLocalRing.ResidueField R)*ρ a
  have cu : centerOneCubic (559:IsLocalRing.ResidueField R) (ρ a)=0 := by
    have e:=congrArg ρ cubic
    simpa only [centerOneCubic,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,ou] using e
  have hc : IntegerPolyRootReplay.eval i38ScaledMonicCubic x=0 :=
    center_one_i38_scaled_monic_root (ρ a) hp cu
  obtain ⟨da,db,dc⟩:=i38_scale_orientation_check
  have d : a01SixRead x (559:IsLocalRing.ResidueField R) centerOneI38ScaleCandidate.numerator=
      IntegerPolyRootReplay.eval centerOneI38ScaleResidue x :=
    i38_six_oriented_read x centerOneI38ScaleCandidate.numerator 909 414 342 hp da db dc
  have iw : ρ w≠0 := by
    have e:=congrArg ρ inverse
    rw [map_mul,map_ofNat,map_one] at e
    intro dead
    rw [dead,zero_mul] at e
    exact zero_ne_one e
  change ρ (a01UnitRead a u w centerOneI38ScaleCandidate)≠0
  simp only [a01UnitRead,map_mul,map_pow,a01_six_read_map,map_ofNat,ou]
  change (ρ w)^centerOneI38ScaleCandidate.exponent*
    a01SixRead x (559:IsLocalRing.ResidueField R) centerOneI38ScaleCandidate.numerator≠0
  rw [d]
  exact mul_ne_zero (pow_ne_zero _ iw) (i38_scale_residue_live x hp hc)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
