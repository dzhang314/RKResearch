module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38OrdinaryWordZero
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38WordExpr
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial
import all RKCert.ReviewedNative.PolynomialFourColumnGuard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! All six literal leading words use only the coefficient-two
pair at slot 4 and the constant pairs at the other slots. The
stock sign and the final mark versus strict hop are unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark omitThree)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (shift_sq)

variable {R : Type*} [CommRing R]

def i38ReplaceFourth (p : Fin 6→Pair R) (q : Pair R) (j : Fin 6) : Pair R :=
  if j=4 then q else p j

private theorem i38_terminal_scaled_mark (g c : R) (pre tail : List (Option (Pair R)))
    (p : Pair R) (F : ℕ→R) (j : ℕ) :
    readTerminal g (pre++(some (archiveScalePair c p)::tail)) F j=
      c*readTerminal g (pre++(some p::tail)) F j := by
  induction pre generalizing j with
  | nil=>simp only [List.nil_append,readTerminal,archiveScalePair]; ring
  | cons s pre ih=>
    cases s <;> simp only [List.cons_append,readTerminal,ih] <;> ring

private theorem i38_pair_ext (p q : Pair R) (x : p.x=q.x) (z : p.z=q.z) : p=q := by
  cases p; cases q; simp_all

theorem i38_fourth_word_linear (g v c : R) (p : Fin 6→Pair R) (d : Pair R) (i : Fin 3)
    (fit : p 4=archiveScalePair c d) :
    historicalOrdinaryE g v p i=c*historicalOrdinaryE g v (i38ReplaceFourth p d) i ∧
      historicalOrdinaryO g v p i=c*historicalOrdinaryO g v (i38ReplaceFourth p d) i := by
  let q:=i38ReplaceFourth p d
  let pre : List (Option (Pair R)):=[some (p (firstMark i)),some (p (secondMark i)),some (p 3)]
  let F:=moment (rearHead g v)
  have i₁ : firstMark i≠4 := by fin_cases i <;> decide
  have i₂ : secondMark i≠4 := by fin_cases i <;> decide
  have i₃ : archiveOpeningIndex (omitThree i)≠4 := by fin_cases i <;> decide
  have q₁ : q (firstMark i)=p (firstMark i) := if_neg i₁
  have q₂ : q (secondMark i)=p (secondMark i) := if_neg i₂
  have q₃ : q 3=p 3 := if_neg (by decide)
  have q₄ : q 4=d := if_pos rfl
  have q₅ : q 5=p 5 := if_neg (by decide)
  have qo : ordinaryPair q i=ordinaryPair p i := if_neg i₃
  change historicalOrdinaryE g v p i=c*historicalOrdinaryE g v q i ∧
    historicalOrdinaryO g v p i=c*historicalOrdinaryO g v q i
  constructor
  · simp only [historicalOrdinaryE,historical_front_word_backwards,historicalOrdinaryMarks,
      List.map_cons,List.map_nil,qo,q₁,q₂,q₃,q₄,q₅]
    change g*(ordinaryPair p i).z*readTerminal g (pre++(some (p 4)::[some (p 5)])) F 0=
      c*(g*(ordinaryPair p i).z*readTerminal g (pre++(some d::[some (p 5)])) F 0)
    rw [fit,i38_terminal_scaled_mark]
    ring
  · simp only [historicalOrdinaryO,historical_front_word_backwards,historicalOrdinaryMarks,
      List.map_cons,List.map_nil,qo,q₁,q₂,q₃,q₄,q₅]
    let C₀:=(ordinaryPair p i).x*(p 5).z-(ordinaryPair p i).z*(p 5).x
    change C₀*readTerminal g (pre++(some (p 4)::[none])) F 0=
      c*(C₀*readTerminal g (pre++(some d::[none])) F 0)
    rw [fit,i38_terminal_scaled_mark]
    ring

noncomputable def i38FourthDivPair (p : Fin 6→Pair R[X]) : Pair R[X] :=
  ⟨(p 4).x.divX.divX,(p 4).z.divX.divX⟩

noncomputable def i38FourthHeadDeck (p : Fin 6→Pair R[X]) (j : Fin 6) : Pair R :=
  archiveMapPair (evalRingHom (0:R)) (i38ReplaceFourth p (i38FourthDivPair p) j)

theorem i38_fourth_head_deck_four (p : Fin 6→Pair R[X]) :
    i38FourthHeadDeck p 4=⟨(p 4).x.coeff 2,(p 4).z.coeff 2⟩ := by
  simp only [i38FourthHeadDeck,i38ReplaceFourth,ite_true,i38FourthDivPair,archiveMapPair,
    coe_evalRingHom,←coeff_zero_eq_eval_zero,coeff_divX]

theorem i38_fourth_head_deck_other (p : Fin 6→Pair R[X]) (j : Fin 6) (ne : j≠4) :
    i38FourthHeadDeck p j=⟨(p j).x.coeff 0,(p j).z.coeff 0⟩ := by
  simp only [i38FourthHeadDeck,i38ReplaceFourth,if_neg ne,archiveMapPair,coe_evalRingHom,
    ←coeff_zero_eq_eval_zero]

theorem i38_fourth_word_head_read (G V : R[X]) (p : Fin 6→Pair R[X]) (i : Fin 3)
    (hx : (X:R[X])^2∣(p 4).x) (hz : (X:R[X])^2∣(p 4).z) :
    (historicalOrdinaryE G V p i).coeff 2=
        historicalOrdinaryE (G.eval 0) (V.eval 0) (i38FourthHeadDeck p) i ∧
      (historicalOrdinaryO G V p i).coeff 2=
        historicalOrdinaryO (G.eval 0) (V.eval 0) (i38FourthHeadDeck p) i := by
  let d:=i38FourthDivPair p
  have h : p 4=archiveScalePair ((X:R[X])^2) d := by
    apply i38_pair_ext
    · exact shift_sq _ hx
    · exact shift_sq _ hz
  obtain ⟨e,o⟩:=i38_fourth_word_linear G V ((X:R[X])^2) p d i h
  constructor
  · rw [e,coeff_X_pow_mul',if_pos (show (2:ℕ)≤2 from le_rfl),Nat.sub_self,coeff_zero_eq_eval_zero]
    exact row_E_map (evalRingHom (0:R)) G V (i38ReplaceFourth p d) i
  · rw [o,coeff_X_pow_mul',if_pos (show (2:ℕ)≤2 from le_rfl),Nat.sub_self,coeff_zero_eq_eval_zero]
    exact row_O_map (evalRingHom (0:R)) G V (i38ReplaceFourth p d) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
