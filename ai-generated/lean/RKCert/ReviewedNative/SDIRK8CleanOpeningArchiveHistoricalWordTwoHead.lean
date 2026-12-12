module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial
import all RKCert.ReviewedNative.PolynomialFourColumnGuard
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Once the six ordinary E/O windows have two initial zeros,
each literal row has a common X². Its stripped constant row is
read from the clock constants and the six E/O coefficients at
degree 2. Thus the whole leading determinant uses only that data. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (shift_sq)

variable {R S : Type*} [CommRing R] [CommRing S]

def historicalRowWithWords (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (i : Fin 3) (E O : R) : Fin 3→R :=
  let x:=ordinaryPair p i
  let q:=g*x.z
  let y:=x.z-x.x
  let B:=archivedBE v q y E O
  let Z:=archivedZE v q y E O
  ![archiveForwardP a x.x q*B,ε*q*Z,ε*y*Z]

def historicalInternalWordHead (g u v : R) (q : Fin 4→R) (E O : Fin 3→R) : R :=
  incidenceDet (fun i=>historicalRowWithWords g v (historicalInternalForward u)
    (historicalInternalEpsilon u) (historicalSixPairs g u v q) i (E i) (O i))

private theorem row_with_words_scale (g v d : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (i : Fin 3) (E O : R) (j : Fin 3) :
    historicalRowWithWords g v a ε p i (d*E) (d*O) j=
      d*historicalRowWithWords g v a ε p i E O j := by
  fin_cases j <;> simp [historicalRowWithWords,archivedBE,archivedZE] <;> ring

private theorem row_with_words_map (f : R→+*S) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (i : Fin 3) (E O : R) (j : Fin 3) :
    f (historicalRowWithWords g v a ε p i E O j)=
      historicalRowWithWords (f g) (f v) (fun k=>f (a k)) (f ε)
        (fun k=>archiveMapPair f (p k)) i (f E) (f O) j := by
  fin_cases j <;> simp [historicalRowWithWords,ordinaryPair,archiveMapPair,archiveForwardP,
    archivedBE,archivedZE,archiveRearD,archiveRearP,archiveRearT,archiveSignedCoefficients,
    archiveFeed,archiveBeta,map_ofNat]

theorem historical_internal_word_head_map (f : R→+*S) (g u v : R) (q : Fin 4→R) (E O : Fin 3→R) :
    f (historicalInternalWordHead g u v q E O)=
      historicalInternalWordHead (f g) (f u) (f v) (fun i=>f (q i))
        (fun i=>f (E i)) (fun i=>f (O i)) := by
  have a : (fun k=>f (historicalInternalForward u k))=historicalInternalForward (f u) := by
    funext k
    fin_cases k <;> simp [historicalInternalForward,map_ofNat]
  have eps : f (historicalInternalEpsilon u)=historicalInternalEpsilon (f u) := by
    simp [historicalInternalEpsilon,map_ofNat]
  have p : (fun k=>archiveMapPair f (historicalSixPairs g u v q k))=
      historicalSixPairs (f g) (f u) (f v) (fun k=>f (q k)) := by
    simp only [historical_six_pairs_read]
    exact funext (archive_deck_map f g u v q)
  simp only [historicalInternalWordHead,incidenceDet,map_add,map_sub,map_mul,row_with_words_map,a,eps,p]

/-- The literal determinant has exactly the claimed prefix if the
six E/O words have no terms before degree 2 and the scalar head
is computed from their degree-2 coefficients. -/
theorem historical_internal_word_two (g u v : R[X]) (q : Fin 4→R[X])
    (e : ∀i,(X:R[X])^2∣historicalOrdinaryE g v (historicalSixPairs g u v q) i)
    (o : ∀i,(X:R[X])^2∣historicalOrdinaryO g v (historicalSixPairs g u v q) i) :
    let p:=historicalSixPairs g u v q
    let E (i : Fin 3):=(historicalOrdinaryE g v p i).coeff 2
    let O (i : Fin 3):=(historicalOrdinaryO g v p i).coeff 2
    let h:=historicalInternalWordHead (g.eval 0) (u.eval 0) (v.eval 0)
      (fun i=>(q i).eval 0) E O
    (X:R[X])^7∣historicalInternalMinor g u v q-C h*X^6 := by
  let p:=historicalSixPairs g u v q
  let E:=historicalOrdinaryE g v p
  let O:=historicalOrdinaryO g v p
  let Ed (i : Fin 3):=(E i).divX.divX
  let Od (i : Fin 3):=(O i).divX.divX
  let F:=historicalInternalWordHead g u v q Ed Od
  let h:=historicalInternalWordHead (g.eval 0) (u.eval 0) (v.eval 0)
    (fun i=>(q i).eval 0) (fun i=>(E i).coeff 2) (fun i=>(O i).coeff 2)
  have rd (i j : Fin 3) : historicalOrdinaryRow g v (historicalInternalForward u)
      (historicalInternalEpsilon u) p i j=
      (X:R[X])^2*historicalRowWithWords g v (historicalInternalForward u)
        (historicalInternalEpsilon u) p i (Ed i) (Od i) j := by
    change historicalRowWithWords g v (historicalInternalForward u) (historicalInternalEpsilon u)
      p i (E i) (O i) j=_
    have he : E i=(X:R[X])^2*Ed i := shift_sq _ (e i)
    have ho : O i=(X:R[X])^2*Od i := shift_sq _ (o i)
    rw [he,ho,row_with_words_scale]
  have I : historicalInternalMinor g u v q=(X:R[X])^6*F := by
    unfold historicalInternalMinor
    have rows : (fun i=>historicalOrdinaryRow g v (historicalInternalForward u)
        (historicalInternalEpsilon u) p i)=
        (fun i j=>(X:R[X])^2*historicalRowWithWords g v (historicalInternalForward u)
          (historicalInternalEpsilon u) p i (Ed i) (Od i) j) := by
      funext i j
      exact rd i j
    change incidenceDet (fun i=>historicalOrdinaryRow g v (historicalInternalForward u)
      (historicalInternalEpsilon u) p i)=_
    rw [rows,incidenceDet_row_scale]
    change ((X:R[X])^2*X^2*X^2)*F=X^6*F
    ring
  have ed (i : Fin 3) : (Ed i).eval 0=(E i).coeff 2 := by
    rw [←coeff_zero_eq_eval_zero]
    simp only [Ed,coeff_divX]
  have od (i : Fin 3) : (Od i).eval 0=(O i).coeff 2 := by
    rw [←coeff_zero_eq_eval_zero]
    simp only [Od,coeff_divX]
  have fh : F.eval 0=h := by
    have read:=historical_internal_word_head_map (evalRingHom (0:R)) g u v q Ed Od
    simpa only [F,h,coe_evalRingHom,ed,od] using read
  obtain ⟨r,hr⟩:=(X_dvd_iff (f:=F-C h)).mpr (by
    rw [coeff_sub,coeff_C_zero,coeff_zero_eq_eval_zero,fh,sub_self])
  refine ⟨r,?_⟩
  change historicalInternalMinor g u v q-C h*X^6=X^7*r
  rw [I]
  calc
    _=X^6*(F-C h) := by ring
    _=_ := by rw [hr]; ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
