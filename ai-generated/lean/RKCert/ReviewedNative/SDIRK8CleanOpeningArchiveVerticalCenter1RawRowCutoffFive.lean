module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawInternalCutoff
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalWordTwoHead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawInternalCutoff
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalWordTwoHead
import all RKCert.ReviewedNative.PolynomialFourColumnGuard
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Five powers in the actual raw diagonal approximation suffice
once every candidate ordinary row has two further factors. Work
in the two exact quotients and construct stripped witnesses;
no cancellation of the puncture is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (shift_sq)

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def historicalInternalRow (g u v : R) (q : Fin 4→R) (i j : Fin 3) : R :=
  historicalOrdinaryRow g v (historicalInternalForward u) (historicalInternalEpsilon u)
    (historicalSixPairs g u v q) i j

theorem historical_internal_row_map (f : R→+*S) (g u v : R) (q : Fin 4→R) (i j : Fin 3) :
    f (historicalInternalRow g u v q i j)=
      historicalInternalRow (f g) (f u) (f v) (fun k=>f (q k)) i j := by
  have a : (fun k=>f (historicalInternalForward u k))=historicalInternalForward (f u) := by
    funext k
    fin_cases k <;> simp [historicalInternalForward,map_ofNat]
  have e : f (historicalInternalEpsilon u)=historicalInternalEpsilon (f u) := by
    simp [historicalInternalEpsilon,map_ofNat]
  have p : (fun k=>archiveMapPair f (historicalSixPairs g u v q k))=
      historicalSixPairs (f g) (f u) (f v) (fun k=>f (q k)) := by
    simp only [historical_six_pairs_read]
    exact funext (archive_deck_map f g u v q)
  simp only [historicalInternalRow,historical_row_map,a,e,p]

theorem historical_internal_row_words_Xsq (g u v : R[X]) (q : Fin 4→R[X]) (i j : Fin 3)
    (e : (X:R[X])^2∣historicalOrdinaryE g v (historicalSixPairs g u v q) i)
    (o : (X:R[X])^2∣historicalOrdinaryO g v (historicalSixPairs g u v q) i) :
    (X:R[X])^2∣historicalInternalRow g u v q i j := by
  let p:=historicalSixPairs g u v q
  let E:=historicalOrdinaryE g v p i
  let O:=historicalOrdinaryO g v p i
  refine ⟨historicalRowWithWords g v (historicalInternalForward u) (historicalInternalEpsilon u)
    p i E.divX.divX O.divX.divX j,?_⟩
  change historicalRowWithWords g v (historicalInternalForward u) (historicalInternalEpsilon u)
    p i E O j=_
  have he : E=(X:R[X])^2*E.divX.divX := shift_sq _ e
  have ho : O=(X:R[X])^2*O.divX.divX := shift_sq _ o
  conv_lhs => rw [he,ho,row_with_words_scale]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open VerticalHistorical (historicalInternalRow historical_internal_row_map historicalInternalMinor
  historical_internal_minor_homogeneous)
open Moment.PrincipalPower

variable {R : Type*} [CommRing R]

private theorem raw_q_close_five (τ g h u v : R) (near : Near τ 5 g h) (i : Fin 4) :
    Near τ 5 (centerOneRawReducedQ g u v i) (centerOneRawReducedQ h u v i) := by
  let f:=Ideal.Quotient.mk (Ideal.span ({τ^5}:Set R))
  have hfg : f g=f h := (near_iff_quotient_eq τ 5 g h).mp near
  apply (near_iff_quotient_eq τ 5 _ _).mpr
  change f (centerOneRawReducedQ g u v i)=f (centerOneRawReducedQ h u v i)
  simp only [center_one_raw_reduced_q_map,hfg]

private theorem internal_minor_uniform_row_factor (τ g u v : R) (r : Fin 4→R)
    (s : Fin 3→Fin 3→R) (fit : ∀i j,historicalInternalRow g u v r i j=τ^2*s i j) :
    historicalInternalMinor g u v r=τ^6*incidenceDet s := by
  change incidenceDet (historicalInternalRow g u v r)=_
  have h : historicalInternalRow g u v r=(fun i j=>τ^2*s i j) :=
    funext (fun i=>funext (fit i))
  rw [h,incidenceDet_row_scale]
  ring

theorem center_one_raw_internal_near39_from_five (τ g h u v : R) (rHat : Fin 4→R)
    (diag : Near τ 5 g h) (qHat : ∀i,centerOneRawReducedQ h u v i=τ^2*rHat i)
    (rowHat : ∀i j,τ^2∣historicalInternalRow h u v rHat i j) :
    Near τ 39 (centerOneRawInternal g u v) (τ^32*historicalInternalMinor h u v rHat) := by
  have q (i : Fin 4) : τ^5∣centerOneRawReducedQ g u v i-centerOneRawReducedQ h u v i :=
    raw_q_close_five τ g h u v diag i
  choose k hk using q
  let r : Fin 4→R:=fun i=>rHat i+τ^3*k i
  have qr (i : Fin 4) : centerOneRawReducedQ g u v i=τ^2*r i := by
    have e:=hk i
    rw [qHat i] at e
    change centerOneRawReducedQ g u v i=τ^2*(rHat i+τ^3*k i)
    linear_combination e
  have rNear (i : Fin 4) : Near τ 3 (r i) (rHat i) := by
    refine ⟨k i,?_⟩
    change (rHat i+τ^3*k i)-rHat i=τ^3*k i
    ring
  have rows (i j : Fin 3) : Near τ 3 (historicalInternalRow g u v r i j)
      (historicalInternalRow h u v rHat i j) := by
    let f:=Ideal.Quotient.mk (Ideal.span ({τ^3}:Set R))
    have hfg : f g=f h := (near_iff_quotient_eq τ 3 g h).mp
      (near_shrink (by decide : 3≤5) diag)
    have hfr : (fun i=>f (r i))=(fun i=>f (rHat i)) :=
      funext (fun i=>(near_iff_quotient_eq τ 3 (r i) (rHat i)).mp (rNear i))
    apply (near_iff_quotient_eq τ 3 _ _).mpr
    change f (historicalInternalRow g u v r i j)=f (historicalInternalRow h u v rHat i j)
    simp only [historical_internal_row_map,hfg,hfr]
  change ∀i j,τ^3∣historicalInternalRow g u v r i j-historicalInternalRow h u v rHat i j at rows
  choose kRow hkRow using rows
  choose sHat hsHat using rowHat
  let s : Fin 3→Fin 3→R:=fun i j=>sHat i j+τ*kRow i j
  have hs (i j : Fin 3) : historicalInternalRow g u v r i j=τ^2*s i j := by
    have e:=hkRow i j
    rw [hsHat i j] at e
    change historicalInternalRow g u v r i j=τ^2*(sHat i j+τ*kRow i j)
    linear_combination e
  have nearDet : Near τ 1 (incidenceDet s) (incidenceDet sHat) := by
    let f:=Ideal.Quotient.mk (Ideal.span ({τ^1}:Set R))
    have tz : f τ=0 := by
      change Ideal.Quotient.mk (Ideal.span ({τ^1}:Set R)) τ=0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_one]
      exact Ideal.mem_span_singleton_self τ
    have read (i j : Fin 3) : f (s i j)=f (sHat i j) := by
      simp only [s,map_add,map_mul,tz,zero_mul,add_zero]
    apply (near_iff_quotient_eq τ 1 _ _).mpr
    change f (incidenceDet s)=f (incidenceDet sHat)
    simp only [incidenceDet,map_add,map_sub,map_mul,read]
  have raw : centerOneRawInternal g u v=τ^32*historicalInternalMinor g u v r := by
    change historicalInternalMinor g u v (centerOneRawReducedQ g u v)=_
    rw [funext qr,historical_internal_minor_homogeneous,←pow_mul]
  obtain ⟨c,hc⟩:=nearDet
  refine ⟨c,?_⟩
  rw [raw,internal_minor_uniform_row_factor τ g u v r s hs,
    internal_minor_uniform_row_factor τ h u v rHat sHat hsHat]
  linear_combination τ^38*hc

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
