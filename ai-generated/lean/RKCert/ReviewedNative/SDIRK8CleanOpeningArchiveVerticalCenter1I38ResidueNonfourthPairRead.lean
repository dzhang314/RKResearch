module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueFourthPairRead
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Away from the fourth index, a literal head pair is an
ordinary constant read. The polynomial path need not agree
with an old path at any positive order for these five pairs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil

variable {R S : Type*} [CommRing R] [CommRing S]

theorem i38_historical_nonfourth_first_three (g u v : R) (q t : Fin 4→R)
    (h₀ : q 0=t 0) (h₁ : q 1=t 1) (h₂ : q 2=t 2) (i : Fin 6) (hne : i≠4) :
    historicalSixPairs g u v q i=historicalSixPairs g u v t i := by
  fin_cases i
  · rfl
  · rfl
  · change (⟨q 1,q 0⟩ : Pair R)=⟨t 1,t 0⟩
    rw [h₀,h₁]
  · exact i38_middle_true_first_three g u v q t h₀ h₁ h₂
  · exact False.elim (hne rfl)
  · change (⟨q 0-q 2,q 0⟩ : Pair R)=⟨t 0-t 2,t 0⟩
    rw [h₀,h₂]

theorem i38_read_nonfourth_pair_coeff_zero (f : R→+*S)
    (G U V : R[X]) (q : Fin 4→R[X]) (g u : S) (t : Fin 4→S)
    (hg : f (G.coeff 0)=g) (hu : f (U.coeff 0)=u) (hv : f (V.coeff 0)=1)
    (h₀ : f ((q 0).coeff 0)=t 0) (h₁ : f ((q 1).coeff 0)=t 1) (h₂ : f ((q 2).coeff 0)=t 2)
    (i : Fin 6) (hne : i≠4) :
    let p:=historicalSixPairs G U V q i
    (⟨f (p.x.coeff 0),f (p.z.coeff 0)⟩ : Pair S)=historicalSixPairs g u 1 t i := by
  let p:=historicalSixPairs G U V q i
  let F:=f.comp (evalRingHom 0)
  let r (k : Fin 4):=f ((q k).coeff 0)
  have e:=i38_historical_pairs_map F G U V q i
  change (⟨f (p.x.eval 0),f (p.z.eval 0)⟩ : Pair S)=
    historicalSixPairs (f (G.eval 0)) (f (U.eval 0)) (f (V.eval 0))
      (fun k=>f ((q k).eval 0)) i at e
  simp only [←coeff_zero_eq_eval_zero,hg,hu,hv] at e
  change (⟨f (p.x.coeff 0),f (p.z.coeff 0)⟩ : Pair S)=historicalSixPairs g u 1 r i at e
  exact e.trans (i38_historical_nonfourth_first_three g u 1 r t h₀ h₁ h₂ i hne)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
