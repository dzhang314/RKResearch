module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClearedTerminalRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualPeeledMinor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ShortH0Head
import Mathlib.Tactic.Ring

@[expose] public section

/-! The remaining residue read belongs to the actual peeled minor.
Clear the two quotients using H₂h₀=481·a²S, never by declaring a
numerical H₀ or a separately chosen auxiliary path. The terminal
nonvanishing premise is deliberately explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0 Moment.PrincipalPower
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Suffix VerticalCenter2Projected
open IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem actual_center_two_minor_ne_zero_of_cleared_read
    (f : NormalizedTable.PointField→+*IsLocalRing.ResidueField R) (g u v a w : R)
    (orient : IsLocalRing.residue R u=559) (center : IsLocalRing.residue R v=2)
    (same : IsLocalRing.residue R a=IsLocalRing.residue R g)
    (ng : IsLocalRing.residue R a≠0) (puncture : v-2≠0)
    (clean : u^2=1+2*u) (cubic : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1)
    (near : Near (v-2) 3 g ((rawGateSecondPath u a w).eval (v-2)))
    (gate : rawGate g u v=0)
    (head :
      let K:=IsLocalRing.ResidueField R
      let x:=IsLocalRing.residue R g
      let r:=archiveRawNormalizedR x (559:K) (2:K)
      let H:=semRead (f.comp orientedBase) x actualH2
      literalClearedTerminalDet x 559 (H*r 2) (481*x^2*orientedWeightedW f x)≠0) :
    archiveCenterMinor 2 g u v ((3:Fin 4).succAbove)≠0 := by
  let ρ:=IsLocalRing.residue R
  let K:=IsLocalRing.ResidueField R
  let x:=ρ g
  let η:=v-2
  let q:=archiveRawNormalizedR g u v
  let r:=archiveRawNormalizedR x (559:K) (2:K)
  let H:=semRead (f.comp orientedBase) x actualH2
  let N:=481*x^2*orientedWeightedW f x
  let B:=H*r 2
  have ou : ρ u=(559:K) := orient
  have ov : ρ v=(2:K) := center
  have sa : ρ a=x := same
  obtain ⟨p,h₀,h₁,s,deck,q₀,_,_,_,su,align₀,align₁,read,p₂,fac⟩:=
    actual_center_two_peeled_minor f g u v a w orient center same ng puncture clean cubic inverse near gate
  have q₂ : ρ (q 2)=r 2 := by
    change ρ (archiveRawNormalizedR g u v 2)=_
    rw [archive_raw_normalized_R_map,ou,ov]
  have q₃ : ρ (q 3)=r 3 := by
    change ρ (archiveRawNormalizedR g u v 3)=_
    rw [archive_raw_normalized_R_map,ou,ov]
  have cle : H*ρ h₀=N := by
    have e:=actual_center_two_H0_cleared_residue f u a w h₀ orient ng clean cubic inverse read
    change semRead (f.comp orientedBase) (ρ a) actualH2*ρ h₀=
      481*(ρ a)^2*orientedWeightedW f (ρ a) at e
    rwa [sa] at e
  have t₀ : ρ s*r 2=ρ h₀ := by
    have e:=congrArg ρ align₀
    change ρ (s*q 2)=ρ h₀ at e
    rwa [map_mul,q₂] at e
  have t₁ : ρ h₁=ρ s*r 3 := by
    have e:=congrArg ρ align₁
    change ρ h₁=ρ (s*q 3) at e
    rwa [map_mul,q₃] at e
  have gain₀ : B*ρ h₀=N*r 2 := by
    calc
      _=(H*ρ h₀)*r 2 := by dsimp only [B]; ring
      _=_ := by rw [cle]
  have gain₁ : B*ρ h₁=N*r 3 := by
    calc
      _=(H*(ρ s*r 2))*r 3 := by rw [t₁]; dsimp only [B]; ring
      _=_ := by rw [t₀,cle]
  have h:=actual_peeled_cleared_terminal_read ρ g u v h₀ h₁ p (559:K) B N ou ov
    q₀ deck p₂ gain₀ gain₁
  have unit : η^12*s^3≠0 := mul_ne_zero (pow_ne_zero _ puncture) (pow_ne_zero _ su.ne_zero)
  intro dead
  rw [fac] at dead
  have zero := (mul_eq_zero.mp dead).resolve_left unit
  exact head (h.symm.trans (by rw [zero,map_zero,mul_zero]))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
