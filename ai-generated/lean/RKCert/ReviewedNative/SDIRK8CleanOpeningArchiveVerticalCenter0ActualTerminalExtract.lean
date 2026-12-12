module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualHeadUnit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalDeckRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckTransport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Extract the literal terminal determinant from the very same
actual cube-cofactor hypotheses as the head-unit theorem. All
clearing is by multiplication until the paid h₀³ is canceled.
This is only a zero transport, not terminal nonvanishing. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open Polynomial SmallProjectiveCubicCut VerticalCenter2Suffix
open NormalizedTable (PointField)
open VerticalCenter0TwoJet (twoJetPoint)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter2Model (rawGate rawGatePoly raw_gate_poly_map)
open VerticalCenter0Euler (actual_center_zero_h0_three_pole_equation actual_center_zero_h0_unit_of_paid_scalar)
open VerticalCenter0MomentModel (actual_center_zero_lifted_S_read compactSExpr)
open IntegerPolyRootReplay

variable {R : Type*} [CommRing R]

def literalCenterZeroTerminalDet (x U B N : R) : R :=
  incidenceDet (factoredOrdinaryRow 0 0 x (0:R) (archiveCleanForwardNumerator U) (2+4*U)
    (literalCenterZeroTerminalDeck x U B N) (2*x*archiveRawNormalizedR x U (0:R) 2))

theorem actual_center_zero_literal_terminal_zero_of_minor [IsDomain R] [CharZero R] [IsLocalRing R]
    (g u v a half t h₀ h₁ : R) (f : PointField→+*IsLocalRing.ResidueField R)
    (inv : (2:R)*half=1)
    (orient : IsLocalRing.residue R u=559)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (puncture : v≠0) (small : IsLocalRing.residue R v=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (near : g-twoJetPoint a v=v^3*t)
    (actual₀ : archiveRawNormalizedR g u v 0=v^3*h₀)
    (actual₁ : archiveRawNormalizedR g u v 1=v^3*h₁)
    (gate : rawGate g u v=0)
    (live₂ : IsLocalRing.residue R (archiveRawNormalizedR a u 0 2)≠0)
    (minor : archiveCenterMinor (0:Fin 3) g u v ((3:Fin 4).succAbove)=0) :
    let F:=IsLocalRing.ResidueField R
    let x:=IsLocalRing.residue R g
    let r:=archiveRawNormalizedR x (559:F) (0:F)
    let D:=((rawGatePoly (559:F) (0:F)).derivative.eval x)
    let N:=(-256*x)*Packing.read x compactSExpr
    literalCenterZeroTerminalDet x (559:F) (12*D*r 2) N=0 := by
  let ρ:=IsLocalRing.residue R
  let F:=IsLocalRing.ResidueField R
  let x:=ρ g
  let U : F:=559
  let r:=archiveRawNormalizedR x U (0:F)
  let D:=((rawGatePoly U (0:F)).derivative.eval x)
  let N:=(-256*x)*Packing.read x compactSExpr
  let B:=12*D*r 2
  have ou : ρ u=U := orient
  have ov : ρ v=(0:F) := small
  have dRead : ρ ((rawGatePoly u (0:R)).derivative.eval a)=D := by
    rw [←eval_map_apply,←derivative_map,raw_gate_poly_map,map_zero,ou,←same]
  have head : 12*(D*ρ h₀)=N := by
    have h:=actual_center_zero_h0_three_pole_equation g u v a half t h₀ h₁
      inv clean root puncture small same near actual₀ actual₁ gate live₂
    have read:=actual_center_zero_lifted_S_read a u f orient clean root
    dsimp only at h read
    rw [read,dRead,←same] at h
    exact h
  have relation : ρ h₀*r 3=ρ h₁*r 2 := by
    have h:=congrArg ρ (center_zero_cube_gate_relation g u v h₀ h₁ puncture actual₀ actual₁ gate)
    simpa only [map_mul,archive_raw_normalized_R_map,ou,ov] using h
  have gain₀ : B*ρ h₀=N*r 2 := calc
    _=12*(D*ρ h₀)*r 2 := by dsimp only [B]; ring
    _=_ := by rw [head]
  have gain₁ : B*ρ h₁=N*r 3 := calc
    _=(12*D)*(ρ h₁*r 2) := by dsimp only [B]; ring
    _=(12*D)*(ρ h₀*r 3) := by rw [relation]
    _=12*(D*ρ h₀)*r 3 := by ring
    _=_ := by rw [head]
  have nonzero : ρ h₀≠0 := by
    have h:=actual_center_zero_h0_unit_of_paid_scalar g u v a half t h₀ h₁ f
      inv orient clean root puncture small same near actual₀ actual₁ gate live₂
    exact (h.map ρ).ne_zero
  let p:=centerZeroFurtherDeck g u v h₀ h₁
  let q (j : Fin 6):=archiveMapPair ρ (p j)
  let d:=centerZeroDefect g u v
  let d':=2*x*r 2
  let M:=incidenceDet (factoredOrdinaryRow 0 (v^3) g v (archiveCleanForwardNumerator u) (2+4*u) p d)
  let T (w : Fin 6→Pair F):=incidenceDet (factoredOrdinaryRow 0 0 x (0:F)
    (archiveCleanForwardNumerator U) (2+4*U) w d')
  have zeroM : M=0 := by
    have h:=center_zero_actual_minor_further_cleared g u v h₀ h₁ puncture actual₀ actual₁ gate
    rw [minor,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 36 puncture)
  have eta : ρ (v^3)=(0:F) := by rw [map_pow,ov]; simp
  have eps : ρ (2+4*u)=2+4*U := by
    simp only [map_add,map_mul,map_ofNat,ou]
  have aMap : (fun i=>ρ (archiveCleanForwardNumerator u i))=archiveCleanForwardNumerator U := by
    funext i
    fin_cases i
    · change ρ (1+u)=1+U
      rw [map_add,map_one,ou]
    · change ρ (u-4)=U-4
      rw [map_sub,map_ofNat,ou]
    · change ρ (5-2*u)=5-2*U
      rw [map_sub,map_mul,map_ofNat,map_ofNat,ou]
  have defectMap : ρ d=d' := by
    change ρ (centerZeroDefect g u v)=_
    rw [center_zero_defect_map,ou,ov]
    change -x*(((0:F)-1)^2*(0-2))*r 2=2*x*r 2
    ring
  have zeroT : T q=0 := by
    have h:=factored_ordinary_det_map ρ (0:Fin 3) (v^3) g v
      (archiveCleanForwardNumerator u) (2+4*u) p d
    rw [eta,ov,aMap,eps,defectMap] at h
    have hm : ρ M=0 := by rw [zeroM,map_zero]
    exact h.symm.trans hm
  have scale : T (rescaleDeck B q)=B^9*T q :=
    factored_ordinary_det_zero_rescale 0 B x (0:F)
      (archiveCleanForwardNumerator U) (2+4*U) q d'
  have erase : T (eraseFifth (rescaleDeck B q))=T (rescaleDeck B q) :=
    congrArg incidenceDet (factored_ordinary_erase_read 0 (0:F) x (0:F)
      (archiveCleanForwardNumerator U) (2+4*U) (rescaleDeck B q) d')
  let w:=literalCenterZeroTerminalDeck x U B N
  have read : eraseFifth (rescaleDeck B q)=weightFourth (ρ h₀) w :=
    center_zero_terminal_scaled_deck ρ g u v h₀ h₁ U B N ou ov gain₀ gain₁
  have dead : T (weightFourth (ρ h₀) w)=0 := by rw [←read,erase,scale,zeroT,mul_zero]
  have fact : T (weightFourth (ρ h₀) w)=(ρ h₀)^3*T w :=
    factored_ordinary_fourth_det_scale 0 (ρ h₀) 0 x (0:F)
      (archiveCleanForwardNumerator U) (2+4*U) w d'
  exact (mul_eq_zero.mp (fact.symm.trans dead)).resolve_left (pow_ne_zero 3 nonzero)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
