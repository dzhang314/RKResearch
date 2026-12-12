module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedDeckRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ZeroParameterScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2OrdinarySuffixScale
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Map the actual peeled center minor to one cleared replacement
deck. The only numerical inputs later will be two side cofactors,
four normalized coordinates, and the paid two clearance scalars. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Suffix VerticalCenter2Row0 VerticalCenter2Projected

variable {R S : Type*} [CommRing R] [CommRing S]

def clearedDeckFromEntries (x u B N r₂ r₃ a₀ b₀ a₁ b₁ : R) : Fin 6→Pair R :=
  ![⟨x*(1+u),1⟩,⟨x*(1+2*u),1⟩,row0P2 x u (N*r₂) (N*r₃),shortThirdPair x u r₂,
    fourthFromEntries x u (2:R) B (N*r₂) (N*r₃) r₂ r₃ a₀ b₀ a₁ b₁,⟨0,0⟩]

def literalClearedTerminalDeck (x u B N : R) : Fin 6→Pair R :=
  let r:=archiveRawNormalizedR x u (2:R)
  let c:=normalized x u (2:R)
  clearedDeckFromEntries x u B N (r 2) (r 3) (c 0).a (c 0).b (c 1).a (c 1).b

def literalClearedTerminalDet (x u B N : R) : R :=
  incidenceDet (factoredOrdinaryRow 2 0 x 2 (archiveCleanForwardNumerator u) (2+4*u)
    (literalClearedTerminalDeck x u B N) (-8*x*archiveRawNormalizedR x u (2:R) 2))

private theorem unmarked_deck_read (η g u v : R) (p : Fin 6→Pair R) (j : Fin 6)
    (m : markOrder j=0) (d : archiveRawReducedDeck g u v=rescaleDeck η p) :
    p j=archiveRawReducedDeck g u v j := by
  have e:=congrFun d j
  simp only [rescaleDeck,m,pow_zero,archiveScalePair,one_mul] at e
  exact e.symm

theorem actual_peeled_cleared_deck (ρ : R→+*S) (g u v h₀ h₁ : R) (p : Fin 6→Pair R)
    (U B N : S) (orient : ρ u=U) (center : ρ v=2)
    (zero : archiveRawNormalizedR g u v 0=(v-2)*h₀)
    (deck : archiveRawReducedDeck g u v=rescaleDeck (v-2) p)
    (pair2 : p 2=row0P2 g u h₀ h₁)
    (gain₀ : B*ρ h₀=N*archiveRawNormalizedR (ρ g) U (2:S) 2)
    (gain₁ : B*ρ h₁=N*archiveRawNormalizedR (ρ g) U (2:S) 3) :
    eraseFifth (rescaleDeck B (fun j=>archiveMapPair ρ
      (putFourth p (projectedFourthWitness g u v h₀ h₁) j)))=
      literalClearedTerminalDeck (ρ g) U B N := by
  let η:=v-2
  let x:=ρ g
  let r:=archiveRawNormalizedR x U (2:S)
  have eta : ρ (v-2)=0 := by simp only [map_sub,map_ofNat,center,sub_self]
  have rz : r 0=0 := by
    simpa only [archive_raw_normalized_R_map,orient,center,map_mul,eta,zero_mul] using congrArg ρ zero
  have raw (j : Fin 6) (m : markOrder j=0) :
      archiveMapPair ρ (p j)=archiveRawReducedDeck x U (2:S) j := by
    rw [unmarked_deck_read η g u v p j m deck,archive_raw_reduced_deck_map,orient,center]
  have p₀ : archiveMapPair ρ (p 0)=⟨x*(1+U),1⟩ :=
    raw 0 (by decide)
  have p₁ : archiveMapPair ρ (p 1)=⟨x*(1+2*U),1⟩ :=
    raw 1 (by decide)
  have q₂ : archiveScalePair B (archiveMapPair ρ (p 2))=row0P2 x U (N*r 2) (N*r 3) := by
    rw [pair2,p2_map,orient,←p2_scale,gain₀,gain₁]
  have q₃ : archiveMapPair ρ (p 3)=shortThirdPair x U (r 2) := by
    rw [raw 3 (by decide)]
    change reducedClockDeck x U (2:S) r 3=_
    rw [read_p3 x U (2:S) r rz,short_third_pair_read]
  have q₄ : archiveScalePair B (archiveMapPair ρ (projectedFourthWitness g u v h₀ h₁))=
      fourthWithScale x U (2:S) B (N*r 2) (N*r 3) (r 2) (r 3) := by
    rw [projected_fourth_witness_map,orient,center,fourth_with_scale_read,gain₀,gain₁]
  funext j
  fin_cases j
  · change archiveScalePair (B^markOrder (0:Fin 6)) (archiveMapPair ρ (p 0))=⟨x*(1+U),1⟩
    rw [show markOrder (0:Fin 6)=0 by decide,pow_zero,p₀]
    simp only [archiveScalePair,one_mul]
  · change archiveScalePair (B^markOrder (1:Fin 6)) (archiveMapPair ρ (p 1))=⟨x*(1+2*U),1⟩
    rw [show markOrder (1:Fin 6)=0 by decide,pow_zero,p₁]
    simp only [archiveScalePair,one_mul]
  · change archiveScalePair (B^markOrder (2:Fin 6)) (archiveMapPair ρ (p 2))=row0P2 x U (N*r 2) (N*r 3)
    rw [show markOrder (2:Fin 6)=1 by decide,pow_one,q₂]
  · change archiveScalePair (B^markOrder (3:Fin 6)) (archiveMapPair ρ (p 3))=shortThirdPair x U (r 2)
    rw [show markOrder (3:Fin 6)=0 by decide,pow_zero,q₃]
    simp only [archiveScalePair,one_mul]
  · change archiveScalePair (B^markOrder (4:Fin 6))
      (archiveMapPair ρ (projectedFourthWitness g u v h₀ h₁))=
        fourthWithScale x U (2:S) B (N*r 2) (N*r 3) (r 2) (r 3)
    rw [show markOrder (4:Fin 6)=1 by decide,pow_one,q₄]
  · rfl

theorem actual_peeled_cleared_terminal_read (ρ : R→+*S) (g u v h₀ h₁ : R) (p : Fin 6→Pair R)
    (U B N : S) (orient : ρ u=U) (center : ρ v=2)
    (zero : archiveRawNormalizedR g u v 0=(v-2)*h₀)
    (deck : archiveRawReducedDeck g u v=rescaleDeck (v-2) p)
    (pair2 : p 2=row0P2 g u h₀ h₁)
    (gain₀ : B*ρ h₀=N*archiveRawNormalizedR (ρ g) U (2:S) 2)
    (gain₁ : B*ρ h₁=N*archiveRawNormalizedR (ρ g) U (2:S) 3) :
    B^9*ρ (incidenceDet (factoredOrdinaryRow 2 (v-2) g v (archiveCleanForwardNumerator u)
      (2+4*u) (putFourth p (projectedFourthWitness g u v h₀ h₁))
      (-g*verticalRest 2 v*archiveRawNormalizedR g u v 2)))=
      literalClearedTerminalDet (ρ g) U B N := by
  let p':=putFourth p (projectedFourthWitness g u v h₀ h₁)
  let q (j : Fin 6):=archiveMapPair ρ (p' j)
  let d:=-g*verticalRest 2 v*archiveRawNormalizedR g u v 2
  let x:=ρ g
  let D:=-8*x*archiveRawNormalizedR x U (2:S) 2
  have eη : ρ (v-2)=0 := by simp only [map_sub,map_ofNat,center,sub_self]
  have eε : ρ (2+4*u)=2+4*U := by simp only [map_mul,map_add,map_ofNat,orient]
  have a : (fun j=>ρ (archiveCleanForwardNumerator u j))=archiveCleanForwardNumerator U := by
    funext j
    fin_cases j
    · change ρ (1+u)=1+U
      rw [map_add,map_one,orient]
    · change ρ (u-4)=U-4
      rw [map_sub,map_ofNat,orient]
    · change ρ (5-2*u)=5-2*U
      rw [map_sub,map_mul,map_ofNat,map_ofNat,orient]
  have dv : ρ d=D := by
    simp only [d,map_neg,map_mul,vertical_rest_map,archive_raw_normalized_R_map,orient,center]
    change -x*((2:S)^3*(2-1)^2)*archiveRawNormalizedR x U (2:S) 2=_
    unfold D
    ring
  have h := factored_ordinary_det_map ρ 2 (v-2) g v (archiveCleanForwardNumerator u) (2+4*u) p' d
  rw [eη,center,a,eε,dv] at h
  have read : eraseFifth (rescaleDeck B q)=literalClearedTerminalDeck x U B N :=
    actual_peeled_cleared_deck ρ g u v h₀ h₁ p U B N orient center zero deck pair2 gain₀ gain₁
  change B^9*ρ (incidenceDet (factoredOrdinaryRow 2 (v-2) g v (archiveCleanForwardNumerator u)
    (2+4*u) p' d))=_
  rw [h]
  have scale := factored_ordinary_det_zero_rescale 2 B x (2:S)
    (archiveCleanForwardNumerator U) (2+4*U) q D
  have back := factored_ordinary_erase_read 2 (0:S) x (2:S)
    (archiveCleanForwardNumerator U) (2+4*U) (rescaleDeck B q) D
  rw [←back,read] at scale
  exact scale.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
