module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalFourthMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MarkedCubeFourthJoin
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ZeroParameterScale
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import Mathlib.Tactic.FinCases

@[expose] public section

/-! One simultaneous slot rescale pays both literal terminal
entries. The scaled actual slot 4 keeps its explicit h₀ factor;
it is not canceled by this ring-map statement. No determinant
is expanded. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter2Suffix VerticalCenter0Peel
open VerticalCenter2Row0 (row0P2 p2_map p2_scale)

variable {R S : Type*} [CommRing R] [CommRing S]

def centerZeroClearedFourth (x U B N : R) : Pair R :=
  let r:=archiveRawNormalizedR x U (0:R)
  centerZeroFourthWithScale x U 0 B (N*r 2) (N*r 3)

def literalCenterZeroTerminalDeck (x U B N : R) : Fin 6→Pair R :=
  let r:=archiveRawNormalizedR x U (0:R)
  ![⟨x*(1+U),1⟩,⟨x*(1+2*U),1⟩,row0P2 x U (N*r 2) (N*r 3),
    archiveRawReducedDeck x U (0:R) 3,centerZeroClearedFourth x U B N,⟨0,0⟩]

private theorem terminal_map_scale (f : R→+*S) (s : R) (p : Pair R) :
    archiveMapPair f (archiveScalePair s p)=archiveScalePair (f s) (archiveMapPair f p) := by
  simp only [archiveMapPair,archiveScalePair,map_mul]

private theorem terminal_scale_comm (s t : R) (p : Pair R) :
    archiveScalePair s (archiveScalePair t p)=archiveScalePair t (archiveScalePair s p) := by
  cases p
  simp only [archiveScalePair,mul_left_comm]

private theorem terminal_deck_read_index (B h : R) (p : Fin 6→Pair R) (p₀ p₁ p₂ p₃ p₄ : Pair R)
    (e₀ : p 0=p₀) (e₁ : p 1=p₁) (e₂ : archiveScalePair B (p 2)=p₂)
    (e₃ : p 3=p₃) (e₄ : archiveScalePair B (p 4)=archiveScalePair h p₄) :
    eraseFifth (rescaleDeck B p)=weightFourth h ![p₀,p₁,p₂,p₃,p₄,⟨0,0⟩] := by
  funext i
  fin_cases i
  · change archiveScalePair (B^0) (p 0)=p₀
    simpa only [pow_zero,archiveScalePair,one_mul] using e₀
  · change archiveScalePair (B^0) (p 1)=p₁
    simpa only [pow_zero,archiveScalePair,one_mul] using e₁
  · change archiveScalePair (B^1) (p 2)=p₂
    simpa only [pow_one] using e₂
  · change archiveScalePair (B^0) (p 3)=p₃
    simpa only [pow_zero,archiveScalePair,one_mul] using e₃
  · change archiveScalePair (B^1) (p 4)=archiveScalePair h p₄
    simpa only [pow_one] using e₄
  · rfl

theorem center_zero_terminal_scaled_deck (f : R→+*S) (g u v h₀ h₁ : R)
    (U B N : S) (orient : f u=U) (center : f v=0)
    (gain₀ : B*f h₀=N*archiveRawNormalizedR (f g) U (0:S) 2)
    (gain₁ : B*f h₁=N*archiveRawNormalizedR (f g) U (0:S) 3) :
    eraseFifth (rescaleDeck B (fun j=>archiveMapPair f (centerZeroFurtherDeck g u v h₀ h₁ j)))=
      weightFourth (f h₀) (literalCenterZeroTerminalDeck (f g) U B N) := by
  let p:=centerZeroFurtherDeck g u v h₀ h₁
  let x:=f g
  let r:=archiveRawNormalizedR x U (0:S)
  have raw (j : Fin 6) (read : p j=archiveRawReducedDeck g u v j) :
      archiveMapPair f (p j)=archiveRawReducedDeck x U (0:S) j := by
    rw [read,archive_raw_reduced_deck_map,orient,center]
  have e₀ : archiveMapPair f (p 0)=⟨x*(1+U),1⟩ := raw 0 rfl
  have e₁ : archiveMapPair f (p 1)=⟨x*(1+2*U),1⟩ := raw 1 rfl
  have e₂ : archiveScalePair B (archiveMapPair f (p 2))=row0P2 x U (N*r 2) (N*r 3) := by
    have q₂ : p 2=row0P2 g u h₀ h₁ := rfl
    rw [q₂,p2_map,orient,←p2_scale,gain₀,gain₁]
  have e₃ : archiveMapPair f (p 3)=archiveRawReducedDeck x U (0:S) 3 := raw 3 rfl
  have e₄ : archiveScalePair B (archiveMapPair f (p 4))=
      archiveScalePair (f h₀) (centerZeroClearedFourth x U B N) := by
    have q₄ : p 4=archiveScalePair h₀ (centerZeroFourthCubicHead g u v h₀ h₁) := rfl
    change _=archiveScalePair (f h₀) (centerZeroFourthWithScale x U (0:S) B (N*r 2) (N*r 3))
    rw [q₄,terminal_map_scale,center_zero_fourth_cubic_head_map,orient,center,terminal_scale_comm,
      center_zero_fourth_bare_scaled,gain₀,gain₁]
  exact terminal_deck_read_index B (f h₀) (fun j=>archiveMapPair f (p j)) _ _ _ _ _ e₀ e₁ e₂ e₃ e₄

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
