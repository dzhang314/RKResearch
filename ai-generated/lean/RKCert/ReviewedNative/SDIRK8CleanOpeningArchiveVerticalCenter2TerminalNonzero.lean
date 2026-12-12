module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SingleBareCarry
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ShortClockUnits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reassemble only the signed terminal factorization. The
determinant is never evaluated numerically. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut ArchiveQ0
open VerticalCenter2Model VerticalCenter2Row0 VerticalCenter2Suffix NormalizedTable
open IntegerPolyRootReplay.QuadraticAffine

theorem literal_cleared_terminal_nonzero {R : Type*} [Field R]
    (f : PointField→+*R) (x : R) (nx : x≠0) (root : centerTwoCubic (559:R) x=0) :
    let r:=archiveRawNormalizedR x (559:R) (2:R)
    let H:=semRead (f.comp orientedBase) x actualH2
    let B:=H*r 2
    let N:=481*x^2*orientedWeightedW f x
    literalClearedTerminalDet x 559 B N≠0 := by
  let r:=archiveRawNormalizedR x (559:R) (2:R)
  let H:=semRead (f.comp orientedBase) x actualH2
  let B:=H*r 2
  let N:=481*x^2*orientedWeightedW f x
  let p:=literalClearedTerminalDeck x (559:R) B N
  let e : R:=2+4*559
  let d : R:= -8*x*r 2
  have clean : (559:R)^2=1+2*559 := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using
      congrArg f (show (559:PointField)^2=1+2*559 by decide)
  have htwo : IsUnit (2:PointField) := isUnit_iff_exists_inv.mpr ⟨516,by decide⟩
  have height : IsUnit (8:PointField) := isUnit_iff_exists_inv.mpr ⟨129,by decide⟩
  have hforty : IsUnit (48:PointField) := isUnit_iff_exists_inv.mpr ⟨537,by decide⟩
  have h481 : IsUnit (481:PointField) := isUnit_iff_exists_inv.mpr ⟨508,by decide⟩
  have n₂ : (2:R)≠0 := (show IsUnit (2:R) from by simpa only [map_ofNat] using htwo.map f).ne_zero
  have n₈ : (8:R)≠0 := (show IsUnit (8:R) from by simpa only [map_ofNat] using height.map f).ne_zero
  have n₄₈ : (48:R)≠0 := (show IsUnit (48:R) from by simpa only [map_ofNat] using hforty.map f).ne_zero
  have n₄₈₁ : (481:R)≠0 := (show IsUnit (481:R) from by simpa only [map_ofNat] using h481.map f).ne_zero
  have nu : (559:R)≠0 := by
    intro dead
    rw [dead,pow_two,zero_mul,mul_zero,add_zero] at clean
    exact zero_ne_one clean
  have ee : e=2*(559:R)^2 := by
    rw [clean]
    unfold e
    ring
  have ne : e≠0 := by
    rw [ee]
    exact mul_ne_zero n₂ (pow_ne_zero 2 nu)
  have sw : orientedWeightedW f x≠0 := (oriented_weighted_W_unit f x clean root).ne_zero
  have r₂ : r 2≠0 := by
    intro dead
    apply sw
    unfold orientedWeightedW
    change r 2*_=0
    rw [dead,zero_mul]
  have nN : N≠0 := mul_ne_zero (mul_ne_zero n₄₈₁ (pow_ne_zero 2 nx)) sw
  have nd : d≠0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n₈) nx) r₂
  let o:=centerTwoShortClockFactors (559:R) (r 2) (r 3)
  have unitO (j : Fin 3) : IsUnit (o j) := oriented_short_clock_factors_unit f x root j
  let p₀ : Pair R:=⟨x*(1+559),1⟩
  let p₁ : Pair R:=⟨x*(1+2*559),1⟩
  let p₂:=row0P2 x (559:R) (N*r 2) (N*r 3)
  have pairs : ordinaryPair p=(![p₀,p₁,p₂] : Fin 3→Pair R) := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨gap₀,gap₁,gap₂,trace⟩:=center_two_cleared_clock_reads x (559:R) N (r 2) (r 3) clean
  have ng₀ : centerTwoClockGap p₀ p₁≠0 := by
    have h : centerTwoClockGap p₀ p₁=x*(559:R) := gap₀
    rw [h]
    exact mul_ne_zero nx nu
  have ng₁ : centerTwoClockGap p₀ p₂≠0 := by
    have h : centerTwoClockGap p₀ p₂=(N*x)*o 0 := gap₁
    rw [h]
    exact mul_ne_zero (mul_ne_zero nN nx) (unitO 0).ne_zero
  have ng₂ : centerTwoClockGap p₁ p₂≠0 := by
    have h : centerTwoClockGap p₁ p₂=(N*x)*o 1 := gap₂
    rw [h]
    exact mul_ne_zero (mul_ne_zero nN nx) (unitO 1).ne_zero
  have delt : centerTwoClockDelta (ordinaryPair p)≠0 := by
    rw [pairs]
    change centerTwoClockGap p₀ p₁*centerTwoClockGap p₀ p₂*centerTwoClockGap p₁ p₂≠0
    exact mul_ne_zero (mul_ne_zero ng₀ ng₁) ng₂
  have tr : centerTwoClockTrace x 559 (ordinaryPair p)≠0 := by
    rw [pairs]
    have h : centerTwoClockTrace x 559 (![p₀,p₁,p₂] : Fin 3→Pair R)=(N*x)*o 2 := trace
    rw [h]
    exact mul_ne_zero (mul_ne_zero nN nx) (unitO 2).ne_zero
  have term (i : Fin 3) : centerTwoTerminal x p i≠0 := by
    have b : IsUnit (centerTwoBareBracket x p i) := literal_cleared_bare_unit f x clean root i
    rw [center_two_terminal_bare_bracket]
    exact mul_ne_zero (mul_ne_zero n₈ (pow_ne_zero 2 nx)) b.ne_zero
  have prod : centerTwoTerminal x p 0*centerTwoTerminal x p 1*centerTwoTerminal x p 2≠0 :=
    mul_ne_zero (mul_ne_zero (term 0) (term 1)) (term 2)
  have hlead : -((48*d)^3)*e^2*x^5≠0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (mul_ne_zero n₄₈ nd)))
      (pow_ne_zero 2 ne)) (pow_ne_zero 5 nx)
  change incidenceDet (factoredOrdinaryRow 2 0 x 2 (archiveCleanForwardNumerator 559) e p d)≠0
  rw [center_two_terminal_det_factor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlead prod) delt) tr

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
