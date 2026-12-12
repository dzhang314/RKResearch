module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ShortClockZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38WordExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38WordExpr
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial

@[expose] public section

/-! One square-divisible literal clock pair pays all six
early ordinary word zeros. The last mark or strict hop stays in
its original stock order. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)
open VerticalCenter2Model (rawGate)

variable {R : Type*} [CommRing R]

private theorem i38_terminal_zero_mark (g : R) (pre tail : List (Option (Pair R)))
    (F : ℕ→R) (j : ℕ) :
    readTerminal g (pre++(some ⟨(0:R),0⟩::tail)) F j=0 := by
  induction pre generalizing j with
  | nil=>simp [readTerminal]
  | cons p pre ih=>
    cases p <;> simp [List.cons_append,readTerminal,ih]

theorem i38_historical_words_dead_fourth (g v : R) (p : Fin 6→Pair R) (i : Fin 3)
    (zero : p 4=⟨0,0⟩) :
    historicalOrdinaryE g v p i=0 ∧ historicalOrdinaryO g v p i=0 := by
  let pre : List (Option (Pair R)):=[some (p (firstMark i)),some (p (secondMark i)),some (p 3)]
  let F:=moment (rearHead g v)
  constructor
  · simp only [historicalOrdinaryE,historical_front_word_backwards]
    change g*(ordinaryPair p i).z*readTerminal g (pre++(some (p 4)::[some (p 5)])) F 0=0
    rw [zero,i38_terminal_zero_mark,mul_zero]
  · simp only [historicalOrdinaryO,historical_front_word_backwards]
    change ((ordinaryPair p i).x*(p 5).z-(ordinaryPair p i).z*(p 5).x)*
      readTerminal g (pre++(some (p 4)::[none])) F 0=0
    rw [zero,i38_terminal_zero_mark,mul_zero]

theorem i38_ordinary_words_Xsq_of_fourth (G V : R[X]) (p : Fin 6→Pair R[X])
    (hx : (X:R[X])^2∣(p 4).x) (hz : (X:R[X])^2∣(p 4).z) :
    (∀i,(X:R[X])^2∣historicalOrdinaryE G V p i) ∧
    (∀i,(X:R[X])^2∣historicalOrdinaryO G V p i) := by
  let f:=i38SecondMap R
  let P:=fun j=>archiveMapPair f (p j)
  have z : P 4=⟨0,0⟩ := by
    change (⟨f (p 4).x,f (p 4).z⟩:Pair (I38SecondQuotient R))=⟨0,0⟩
    rw [(i38_second_map_zero_iff _).mpr hx,(i38_second_map_zero_iff _).mpr hz]
  constructor
  · intro i
    apply (i38_second_map_zero_iff _).mp
    change f (historicalOrdinaryE G V p i)=0
    rw [row_E_map]
    exact (i38_historical_words_dead_fourth (f G) (f V) P i z).1
  · intro i
    apply (i38_second_map_zero_iff _).mp
    change f (historicalOrdinaryO G V p i)=0
    rw [row_O_map]
    exact (i38_historical_words_dead_fourth (f G) (f V) P i z).2

theorem i38_gate_forces_ordinary_words_Xsq [IsDomain R] (G U V : R[X])
    (gUnit : IsUnit (G.coeff 0)) (two : IsUnit (2:R)) (v₀ : V.coeff 0=1)
    (rUnit : IsUnit ((archiveRawNormalizedR G U V 2).coeff 0))
    (h₀ : (X:R[X])^2∣archiveRawNormalizedR G U V 0)
    (h₁ : (X:R[X])^2∣archiveRawNormalizedR G U V 1)
    (gate : (X:R[X])^5∣rawGate G U V) :
    let p:=historicalSixPairs G U V (i38StrippedQPath G U V)
    (∀i,(X:R[X])^2∣historicalOrdinaryE G V p i) ∧
    (∀i,(X:R[X])^2∣historicalOrdinaryO G V p i) := by
  obtain ⟨hx,hz⟩:=i38_stripped_fourth_middle_Xsq G U V gUnit two v₀ rUnit h₀ h₁ gate
  exact i38_ordinary_words_Xsq_of_fourth G V _ hx hz

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
