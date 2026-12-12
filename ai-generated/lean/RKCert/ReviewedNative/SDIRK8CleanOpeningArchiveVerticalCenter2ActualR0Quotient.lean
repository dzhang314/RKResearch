module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2DeckTransport
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateTangent
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

/-! The actual R₀ principal-factor witness is the z coordinate
of the transported marked deck slot 2. Its residue is the first
formal raw cofactor coefficient, not an independently chosen jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0 Moment Moment.PrincipalPower
open VerticalCenter2Deck VerticalCenter2Model VerticalCenter2Suffix
open ArchiveQ0.ExteriorPencil.ReducedDeck

variable {R S : Type*} [CommRing R] [CommRing S]

theorem actual_center_two_R0_principal_head (ρ : R→+*S) (g u v a : R) (G : R[X])
    (center : ρ v=2) (origin : G.eval 0=a) (clean : u^2=1+2*u)
    (cubic : centerTwoCubic u a=0)
    (near : Near (v-2) 3 g (G.eval (v-2))) :
    ∃ h : R,archiveRawNormalizedR g u v 0=(v-2)*h ∧
      ρ h=ρ ((rawCofactorPath G u 0).coeff 1) := by
  let η:=v-2
  have ηsmall : ρ η=0 := by simp only [η,map_sub,center,map_ofNat,sub_self]
  have mark : markOrder (2:Fin 6)=1 := by decide
  obtain ⟨p,hDeck,hNear,_⟩:=actual_center_two_deck_transport g u v a G origin clean cubic near
  let h:=(p (2:Fin 6)).z
  have eq := congrArg (fun b : Pair R=>b.z) (congrFun hDeck (2:Fin 6))
  change archiveRawNormalizedR g u v 0=η^markOrder (2:Fin 6)*h at eq
  rw [mark,pow_one] at eq
  have samePoly : (literalDeckPath G u (2:Fin 6)).z=rawCofactorPath G u 0 := rfl
  have normalized : (normalizedDeckPath G u (2:Fin 6)).z=(rawCofactorPath G u 0).divX := by
    rw [normalizedDeckPath,ite_eq_left mark]
    change ((literalDeckPath G u (2:Fin 6)).z).divX=_
    rw [samePoly]
  have readZ : (evalNormalizedDeckPath G u η (2:Fin 6)).z=
      (rawCofactorPath G u 0).divX.eval η := by
    change ((normalizedDeckPath G u (2:Fin 6)).z).eval η=_
    rw [normalized]
  have close : Near η 2 h ((rawCofactorPath G u 0).divX.eval η) := by
    have ey : Near η 2 h (evalNormalizedDeckPath G u η (2:Fin 6)).z :=
      (hNear (2:Fin 6)).2
    rwa [readZ] at ey
  have head := residue_of_principal_near ρ η 2 h _ ηsmall (by decide) close
  refine ⟨h,eq,head.trans ?_⟩
  calc
    _=((rawCofactorPath G u 0).divX.map ρ).eval (ρ η) := by rw [eval_map_apply]
    _=_ := by rw [ηsmall,←coeff_zero_eq_eval_zero,coeff_map,coeff_divX]

/-- A nonzero residue of the formal coefficient gives an actual
unit quotient, and at a puncture the literal raw cofactor is
nonzero. Neither statement inverts an evaluated eta. -/
theorem actual_center_two_R0_unit_principal_head [IsDomain R] [IsLocalRing R]
    (g u v a : R) (G : R[X])
    (center : IsLocalRing.residue R v=2) (puncture : v-2≠0)
    (origin : G.eval 0=a) (clean : u^2=1+2*u)
    (cubic : centerTwoCubic u a=0)
    (near : Near (v-2) 3 g (G.eval (v-2)))
    (live : IsLocalRing.residue R ((rawCofactorPath G u 0).coeff 1)≠0) :
    ∃ h : R,archiveRawNormalizedR g u v 0=(v-2)*h ∧ IsUnit h ∧
      archiveRawNormalizedR g u v 0≠0 := by
  obtain ⟨h,e,read⟩:=actual_center_two_R0_principal_head
    (IsLocalRing.residue R) g u v a G center origin clean cubic near
  have nz : IsLocalRing.residue R h≠0 := by rwa [read]
  have unit : IsUnit h := (IsLocalRing.residue_ne_zero_iff_isUnit h).mp nz
  refine ⟨h,e,unit,?_⟩
  rw [e]
  exact mul_ne_zero puncture unit.ne_zero

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
