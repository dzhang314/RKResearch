module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalWord
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedPhysical
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact vertical divisibility is an ideal-quotient consequence
of the three terminal identities, not a modular or sampled test.
The monic quotient is therefore available before residue reduction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut IntegralWord ArchiveQ0 Polynomial
open ArchiveQ0.ExteriorPencil.ReducedDeck
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem divided_signed_word_map (f : R→+*S) (g v : R)
    (w : List (Option (Pair R))) (j : ℕ) :
    f (signedArchiveFlow g v w j)=signedArchiveFlow (f g) (f v) (w.map (mapOp f)) j := by
  simp [signedArchiveFlow,flow_map,List.map_append,mapOp,map_ofNat]

private theorem divided_pair_word_map (f : R→+*S) (p : Fin 6→Pair R) (i : Fin 4) :
    (archivePairWord p i).map (mapOp f)=archivePairWord (fun k=>archiveMapPair f (p k)) i := by
  simp [archivePairWord,List.map_map,Function.comp_def,mapOp,archiveMapPair]

theorem archive_divided_E_map (f : R→+*S) (g v : R) (p : Fin 6→Pair R) (i : Fin 4) :
    f (archiveDividedE g v p i)=
      archiveDividedE (f g) (f v) (fun k=>archiveMapPair f (p k)) i := by
  simp [archiveDividedE,divided_signed_word_map,divided_pair_word_map,mapOp,archiveMapPair]

theorem archive_divided_row_map (f : R→+*S) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) (k : Fin 3) :
    f (archiveDividedRow g v a ε p rho i k)=
      archiveDividedRow (f g) (f v) (fun j=>f (a j)) (f ε)
        (fun j=>archiveMapPair f (p j)) (archiveMapPair f rho) i k := by
  by_cases fourth : i=3
  · fin_cases k <;> simp [archiveDividedRow,fourth,archive_divided_E_map,archive_nodalO_map,
      archiveDividedBE,archiveDividedZE,archiveRearD,archiveRearT,archiveRearPWithoutBeta,
      archiveSignedCoefficients,archiveFeed,archiveBeta,archiveFifthNumerator,archiveForwardP,
      archiveForwardT,archiveMapPair,map_ofNat]
  · fin_cases k <;> simp [archiveDividedRow,fourth,archive_divided_E_map,archive_nodalO_map,
      archiveDividedBE,archiveDividedZE,archiveRearD,archiveRearT,archiveRearPWithoutBeta,
      archiveSignedCoefficients,archiveFeed,archiveBeta,archiveForwardP,archiveMapPair,map_ofNat]

private theorem archive_cut_map (f : R→+*S) (g v : R) :
    f (cut g v)=cut (f g) (f v) := by simp [cut,map_ofNat]

/-- The exact center divisor, not merely its residue, divides
every entry when it divides the rear-pair defect. -/
theorem archive_divided_row_center_dvd (c : Fin 3) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) (k : Fin 3)
    (rear : verticalFactor c v∣(p 5).x-(p 5).z*(1-cut g v)) :
    verticalFactor c v∣archiveDividedRow g v a ε p rho i k := by
  let I : Ideal R:=Ideal.span {verticalFactor c v}
  let φ:=Ideal.Quotient.mk I
  let p' : Fin 6→Pair (R⧸I):=fun j=>archiveMapPair φ (p j)
  have zero : verticalFactor c (φ v)=0 := by
    rw [←verticalFactor_map φ c v]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have r0 : φ ((p 5).x-(p 5).z*(1-cut g v))=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr rear)
  have fit : (p' 5).x=(p' 5).z*(1-cut (φ g) (φ v)) := by
    apply sub_eq_zero.mp
    simpa only [p',archiveMapPair,map_sub,map_mul,map_one,archive_cut_map] using r0
  apply Ideal.mem_span_singleton.mp
  change archiveDividedRow g v a ε p rho i k∈I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ (archiveDividedRow g v a ε p rho i k)=0
  rw [archive_divided_row_map]
  exact archive_divided_vertical_row_zero c (φ g) (φ v) (fun j=>φ (a j)) (φ ε)
    p' (archiveMapPair φ rho) i k zero fit

theorem raw_rear_pair_defect (g u v : R) :
    let p:=archiveRawReducedDeck g u v
    (p 5).x-(p 5).z*(1-cut g v)=
      -g*rearGuard v*archiveRawNormalizedR g u v 2 := by
  simp [archiveRawReducedDeck,reducedClockDeck,reducedCofactors,undo,residualCofactors]
  ring

/-- The raw-R row carries all three center factors over any ring.
There is no clean relation or arithmetic gate in this payment. -/
theorem archive_raw_row_center_dvd (c : Fin 3) (g u v : R) (i : Fin 4) (k : Fin 3) :
    verticalFactor c v∣archiveRawDividedRow g u v i k := by
  unfold archiveRawDividedRow
  apply archive_divided_row_center_dvd
  rw [raw_rear_pair_defect]
  obtain ⟨w,hw⟩:=vertical_factor_dvd_guard c v
  refine ⟨-g*w*archiveRawNormalizedR g u v 2,?_⟩
  rw [hw]
  ring

/-- The three monic center factors have pairwise unit differences
once 2 is a unit, as in the oriented 1031-place. -/
theorem archive_raw_vertical_product_dvd (h2 : IsUnit (2:R)) (g u : R) (i : Fin 4) (k : Fin 3) :
    rearGuard (X:R[X])∣archiveRawDividedRow (C g) (C u) X i k := by
  let P:=archiveRawDividedRow (C g) (C u) (X:R[X]) i k
  have d0 : (X:R[X])^3∣P:=archive_raw_row_center_dvd 0 (C g) (C u) X i k
  have d1 : ((X:R[X])-1)^2∣P:=archive_raw_row_center_dvd 1 (C g) (C u) X i k
  have d2 : (X:R[X])-2∣P:=archive_raw_row_center_dvd 2 (C g) (C u) X i k
  have c01 : IsCoprime (X:R[X]) (X-1):=⟨1,-1,by ring⟩
  have c12 : IsCoprime ((X:R[X])-1) (X-2):=⟨1,-1,by ring⟩
  obtain ⟨z,hz⟩:=isUnit_iff_exists_inv'.mp h2
  have c02 : IsCoprime (X:R[X]) (X-2) := by
    refine ⟨C z,-C z,?_⟩
    calc
      _=C z*(2:R[X]):=by ring
      _=C (z*2):=by simp only [map_mul,map_ofNat]
      _=1:=by rw [hz,map_one]
  have cp01 : IsCoprime ((X:R[X])^3) ((X-1)^2):=c01.pow
  have cp02 : IsCoprime ((X:R[X])^3) (X-2):=c02.pow_left
  have cp12 : IsCoprime (((X:R[X])-1)^2) (X-2):=c12.pow_left
  exact (cp02.mul_left cp12).mul_dvd (cp01.mul_dvd d0 d1) d2

theorem rearGuard_monic : (rearGuard (X:R[X])).Monic := by
  have m0 : (X:R[X]).Monic:=monic_X
  have m1 : ((X:R[X])-1).Monic:=by simpa using monic_X_sub_C (1:R)
  have m2 : ((X:R[X])-2).Monic:=by simpa only [map_ofNat] using monic_X_sub_C (2:R)
  exact ((m0.pow 3).mul (m1.pow 2)).mul m2

noncomputable def archiveVerticalRowQuotient (g u : R) (i : Fin 4) (k : Fin 3) : R[X] :=
  archiveRawDividedRow (C g) (C u) X i k /ₘ rearGuard X

theorem archive_raw_vertical_factor (h2 : IsUnit (2:R)) (g u : R) (i : Fin 4) (k : Fin 3) :
    archiveRawDividedRow (C g) (C u) X i k=
      rearGuard (X:R[X])*archiveVerticalRowQuotient g u i k := by
  have h:=modByMonic_add_div (archiveRawDividedRow (C g) (C u) (X:R[X]) i k) (rearGuard X)
  have hz:=(modByMonic_eq_zero_iff_dvd (rearGuard_monic (R:=R))).mpr
    (archive_raw_vertical_product_dvd h2 g u i k)
  rw [hz,zero_add] at h
  exact h.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
