module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearSignedScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortScaledSuffix
import Mathlib.Tactic.Ring

@[expose] public section

/-! Join the slot and rear ledgers on the literal short
deck. All band values are exact symbolic polynomials here;
a later finite certificate can replace them in its quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open VerticalCenter1Sparse (rearScaledDeck rearSlotWeights)
open VerticalCenter2Suffix (readSuffix suffixWord)

variable {K : Type*} [CommRing K]

noncomputable def quadraticI3PhysicalSuffixBands (u v s : K[X]) (q : Fin 4→K[X]) : Fin 4→K[X] :=
  let p:=quadraticI3ShortDeck u v q
  quadraticI3SuffixBands
    (s*quadraticI3LeftCore X u v (q 0) (q 2).divX) (s*(p 3).z)
    (s*quadraticI3LeftMassCore X v u (q 0) (q 1).divX)
    (s*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX)

noncomputable def quadraticI3IntegralShortModel (u v d l s : K[X]) (q : Fin 4→K[X]) : K[X] :=
  let w:=quadraticI3IntegerSlotWeights l s
  let deck:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
  let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
  let S:=quadraticI3SuffixFromBands X (quadraticI3PhysicalSuffixBands u v s q)
  quadraticI3GradedSignedShort X d (fun i=>2*archiveCleanForwardNumerator u i) deck n S
    (quadraticI3ExactGradedPowers d v)

theorem quadratic_I3_integer_read_suffix (l s : K[X]) (p : Fin 6→Pair K[X]) (T : ℕ→K[X]) (j : ℕ) :
    readSuffix X (quadraticI3SlotScaledDeck (quadraticI3IntegerSlotWeights l s) p) T j=
      readSuffix X (rearScaledDeck s s p) T j := by
  simp [readSuffix,suffixWord,quadraticI3SlotScaledDeck,quadraticI3IntegerSlotWeights,rearScaledDeck,rearSlotWeights]

theorem quadratic_I3_integral_short_ledger (u v d l s : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (h2 : (q 2).coeff 0=0) :
    quadraticI3IntegralShortModel u v d l s q=
      ((2:K[X])^7*l^9*s^6*d^20)*quadraticI3ShortPolynomial u v q := by
  let a:=archiveCleanForwardNumerator u
  let p:=quadraticI3ShortDeck u v q
  let w:=quadraticI3IntegerSlotWeights l s
  let deck:=quadraticI3SlotScaledDeck w p
  let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
  let S:=quadraticI3SuffixFromBands X (quadraticI3PhysicalSuffixBands u v s q)
  have suffix (T : ℕ→K[X]) (j : ℕ) :
      readSuffix X deck T j=quadraticI3SuffixHead S T j :=
    (quadratic_I3_integer_read_suffix l s p T j).trans (quadratic_I3_short_scaled_suffix u v s q h1 h2 T j)
  change quadraticI3GradedSignedShort X d (fun i=>2*a i) deck n S (quadraticI3ExactGradedPowers d v)=_
  rw [quadratic_I3_graded_signed_short X d v (fun i=>2*a i) deck n S (quadraticI3ExactGradedPowers d v)
    (quadratic_I3_exact_graded_powers d v) suffix]
  change d^20*quadraticI3Short X v (fun i=>2*a i)
      (quadraticI3SlotScaledDeck (quadraticI3IntegerSlotWeights l s) p)
      (quadraticI3SlotScaledOpenings (quadraticI3IntegerSlotWeights l s) (quadraticI3ShortOpenings u q))=_
  rw [quadratic_I3_short_integer_slot_ledger]
  change d^20*(((2:K[X])^7*l^9*s^6)*quadraticI3ShortPolynomial u v q)=_
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
