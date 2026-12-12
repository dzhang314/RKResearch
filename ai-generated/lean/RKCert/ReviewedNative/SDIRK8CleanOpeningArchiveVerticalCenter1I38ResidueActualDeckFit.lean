module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ActualHeadMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNonfourthPairRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueShortPath
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueQShortFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP3
import Mathlib.Tactic.FinCases

@[expose] public section

/-! All six actual marked pair reads, with the independent
model fourth-pair coefficient still an explicit premise.
Only these six pairs and the front q constants feed the head. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut MonicCoefficientModel
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter2Model (rawGate)

local instance : Fact (1<1031) := ⟨by decide⟩

private theorem i38_cubic_p4_fit_constant (i : Fin 4) :
    MonicCoefficientModel.coeff (i38CubicDeckQ i) (0:Fin 3)=i38CubicHeadQ i := by
  simp only [i38CubicDeckQ,i38CubicHeadQ,i38CubicTimeData,coeff_ofCoeffs] <;> rfl

theorem i38_cubic_literal_nonfourth_pairs (i : Fin 6) (h : i≠4) :
    historicalSixPairs i38CubicA (559:I38ResidueCubic) 1 i38CubicHeadQ i=i38CubicHeadDeck i := by
  fin_cases i
  · change (⟨i38CubicA*(1+559),1⟩ : Pair I38ResidueCubic)=i38CubicHeadDeck 0
    congr 1 <;> decide
  · change (⟨i38CubicA*(1+2*559),1⟩ : Pair I38ResidueCubic)=i38CubicHeadDeck 1
    congr 1 <;> decide
  · change (⟨i38CubicHeadQ 1,i38CubicHeadQ 0⟩ : Pair I38ResidueCubic)=i38CubicHeadDeck 2
    congr 1 <;> decide
  · exact i38_cubic_p3_pair_checked
  · exact False.elim (h rfl)
  · change (⟨i38CubicHeadQ 0-i38CubicHeadQ 2,i38CubicHeadQ 0⟩ : Pair I38ResidueCubic)=i38CubicHeadDeck 5
    congr 1 <;> decide

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]

theorem i38_monic_residue_actual_deck_fit (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559)
    (slope : IsUnit (i38MonicScale a u)) (root : centerOneCubic (559:S) (f a)=0)
    (literal : rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear=0)
    (columns : ∀i,normalized i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i=
      i38CubicNormalizedData i)
    (P4 : let p:=historicalMiddlePair i38CubicShortG (559:I38CubicTime 2) i38CubicShortV (![i38CubicDeckQ 0,i38CubicDeckQ 1,0,0] : Fin 4→I38CubicTime 2) false
      MonicCoefficientModel.coeff p.x (2:Fin 3)=(i38CubicHeadDeck 4).x ∧
      MonicCoefficientModel.coeff p.z (2:Fin 3)=(i38CubicHeadDeck 4).z) :
    let ϕ:=i38CubicMap (f a) hp root
    (∀i,archiveMapPair f (i38MonicHeadDeck a u i)=archiveMapPair ϕ (i38CubicHeadDeck i)) ∧
      f ((i38MonicStrippedQ a u 0).eval 0)=ϕ (i38CubicHeadQ 0) ∧
      f ((i38MonicStrippedQ a u 1).eval 0)=ϕ (i38CubicHeadQ 1) := by
  let ϕ:=i38CubicMap (f a) hp root
  let G:=i38MonicDiagonal a u 4
  let V:=i38MonicRear a u
  let Q:=i38MonicStrippedQ a u
  let P:=i38MonicStrippedDeck a u
  have nums:=i38_cubic_stock_q012_short_fit columns
  have q₂ := nums.2.2.trans (i38_cubic_p4_fit_constant 2)
  obtain ⟨qa,qb,qc⟩:=i38_monic_residue_q012_coeff f a u live clean cubic hp orientation slope root literal
    (i38CubicDeckQ 0) (i38CubicDeckQ 1) (i38CubicHeadQ 2) nums.1 nums.2.1 q₂
  have q₀ : f ((Q 0).coeff 0)=ϕ (i38CubicHeadQ 0) :=
    (qa 0).trans (congrArg ϕ (i38_cubic_p4_fit_constant 0))
  have q₁ : f ((Q 1).coeff 0)=ϕ (i38CubicHeadQ 1) :=
    (qb 0).trans (congrArg ϕ (i38_cubic_p4_fit_constant 1))
  have r₂ : f ((Q 2).coeff 0)=ϕ (i38CubicHeadQ 2) := qc
  have low:=i38_monic_residue_low_g_u_v f a u live clean cubic hp orientation slope root literal
  have fqa := i38_jet_mk_of_coeff f ϕ (Q 0) (i38CubicDeckQ 0) qa
  have fqb := i38_jet_mk_of_coeff f ϕ (Q 1) (i38CubicDeckQ 1) qb
  have fourth:=i38_read_fourth_pair_of_low_model f ϕ G (C u) V Q
    i38CubicShortG (559:I38CubicTime 2) i38CubicShortV (i38CubicDeckQ 0) (i38CubicDeckQ 1)
    low.1 low.2.1 low.2.2 fqa fqb
  have init:=i38_monic_path_initials a u 4 (by decide) clean cubic
  have aϕ : ϕ i38CubicA=f a := i38_cubic_map_a (f a) hp root
  have g₀ : f (G.coeff 0)=ϕ i38CubicA := (congrArg f init.1).trans aϕ.symm
  have u₀ : f ((C u).coeff 0)=ϕ (559:I38ResidueCubic) := by
    rw [coeff_C_zero,orientation,map_ofNat]
  have v₀ : f (V.coeff 0)=1 := by
    change f ((i38MonicRear a u).coeff 0)=1
    rw [init.2.2.1,map_one]
  change (∀i,archiveMapPair f (i38FourthHeadDeck P i)=archiveMapPair ϕ (i38CubicHeadDeck i)) ∧
    f ((Q 0).eval 0)=ϕ (i38CubicHeadQ 0) ∧ f ((Q 1).eval 0)=ϕ (i38CubicHeadQ 1)
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i=4
    · subst i
      rw [i38_fourth_head_deck_four]
      change (⟨f ((P 4).x.coeff 2),f ((P 4).z.coeff 2)⟩ : Pair S)=
        ⟨ϕ (i38CubicHeadDeck 4).x,ϕ (i38CubicHeadDeck 4).z⟩
      have x := fourth.1.trans (congrArg ϕ P4.1)
      have z := fourth.2.trans (congrArg ϕ P4.2)
      exact congrArg₂ (fun x' z'=> (⟨x',z'⟩ : Pair S)) x z
    · rw [i38_fourth_head_deck_other _ i h]
      have read:=i38_read_nonfourth_pair_coeff_zero f G (C u) V Q
        (ϕ i38CubicA) (ϕ (559:I38ResidueCubic)) (fun j=>ϕ (i38CubicHeadQ j))
        g₀ u₀ v₀ q₀ q₁ r₂ i h
      have map:=i38_historical_pairs_map ϕ i38CubicA (559:I38ResidueCubic) 1 i38CubicHeadQ i
      rw [map_one] at map
      exact read.trans (map.symm.trans (congrArg (archiveMapPair ϕ) (i38_cubic_literal_nonfourth_pairs i h)))
  · exact (congrArg f (coeff_zero_eq_eval_zero (Q 0))).symm.trans q₀
  · exact (congrArg f (coeff_zero_eq_eval_zero (Q 1))).symm.trans q₁

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
