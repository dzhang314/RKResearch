module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualR0Head
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedFourthPeel
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.Ring

@[expose] public section

/-! The already paid R₀ quotient and raw gate make the two actual
front coefficients proportional to R₂,R₃. The exact projected peel
uses the literal deck, never a new jet or arithmetic table. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Suffix VerticalCenter2Row0 VerticalCenter2Projected

variable {R : Type*} [CommRing R]

private theorem scale_pair_comp (s t : R) (p : Pair R) :
    archiveScalePair s (archiveScalePair t p)=archiveScalePair (s*t) p := by
  cases p
  simp only [archiveScalePair,mul_assoc]

private theorem scale_pair_cancel [IsDomain R] {s : R} {p q : Pair R}
    (live : s≠0) (h : archiveScalePair s p=archiveScalePair s q) : p=q := by
  apply row_pair_eq
  · apply mul_left_cancel₀ live
    exact congrArg (fun p : Pair R=>p.x) h
  · apply mul_left_cancel₀ live
    exact congrArg (fun p : Pair R=>p.z) h

/-- The paid weighted unit has R₂ as a factor, also for the actual
integral diagonal with those same residue coordinates. -/
theorem actual_center_two_R2_unit [IsLocalRing R]
    (f : NormalizedTable.PointField→+*IsLocalRing.ResidueField R) (g u v : R)
    (orientation : IsLocalRing.residue R u=559) (center : IsLocalRing.residue R v=2)
    (clean : u^2=1+2*u)
    (root : centerTwoCubic (559:IsLocalRing.ResidueField R) (IsLocalRing.residue R g)=0) :
    IsUnit (archiveRawNormalizedR g u v 2) := by
  let ρ:=IsLocalRing.residue R
  have ou : ρ u=(559:IsLocalRing.ResidueField R) := orientation
  have ov : ρ v=(2:IsLocalRing.ResidueField R) := center
  have rc : (559:IsLocalRing.ResidueField R)^2=1+2*559 := by
    simpa only [map_pow,map_add,map_mul,map_one,map_ofNat,ou] using congrArg ρ clean
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change ρ (archiveRawNormalizedR g u v 2)≠0
  rw [archive_raw_normalized_R_map,ou,ov]
  intro dead
  have unit:=oriented_weighted_W_unit f (ρ g) rc root
  unfold orientedWeightedW at unit
  exact unit.ne_zero (by simp only [dead,zero_mul])

/-- Both marked pair reads after exact cancellation of η. Only the
already paid nonzero η and an inverse of R₂ are used. -/
theorem actual_fourth_peel_from_quotient [IsDomain R] (g u v h₀ j : R)
    (p : Fin 6→Pair R)
    (puncture : v-2≠0) (gate : rawGate g u v=0)
    (q₀ : archiveRawNormalizedR g u v 0=(v-2)*h₀)
    (inverse : j*archiveRawNormalizedR g u v 2=1)
    (deck : archiveRawReducedDeck g u v=rescaleDeck (v-2) p) :
    let r:=archiveRawNormalizedR g u v
    let s:=j*h₀
    let h₁:=s*r 3
    r 1=(v-2)*h₁ ∧ s*r 2=h₀ ∧
      p 2=row0P2 g u h₀ h₁ ∧
      p 4=archiveScalePair ((v-2)*s) (projectedFourthWitness g u v h₀ h₁) := by
  let η:=v-2
  let r:=archiveRawNormalizedR g u v
  let s:=j*h₀
  let h₁:=s*r 3
  have liveη : η≠0 := puncture
  have e₀ : r 0=η*h₀ := q₀
  have inv : j*r 2=1 := inverse
  have live : r 2≠0 := by
    intro dead
    exact zero_ne_one (by simpa only [dead,mul_zero] using inv)
  have ss : s*r 2=h₀ := by
    change (j*h₀)*r 2=h₀
    rw [mul_right_comm j h₀,inv,one_mul]
  have gt : r 0*r 3=r 1*r 2 := sub_eq_zero.mp (show r 0*r 3-r 1*r 2=0 from gate)
  have t : h₁*r 2=h₀*r 3 := by
    change (s*r 3)*r 2=h₀*r 3
    rw [mul_right_comm s (r 3),ss]
  have e₁ : r 1=η*h₁ := by
    apply mul_right_cancel₀ live
    calc
      _=r 0*r 3 := gt.symm
      _=η*(h₀*r 3) := by rw [e₀,mul_assoc]
      _=η*(h₁*r 2) := by rw [t]
      _=_ := (mul_assoc _ _ _).symm
  have d₂ : row0P2 g u (r 0) (r 1)=archiveScalePair η (p 2) := by
    have h:=congrFun deck (2:Fin 6)
    change reducedClockDeck g u v r 2=archiveScalePair (η^markOrder (2:Fin 6)) (p 2) at h
    rwa [read_p2,show markOrder (2:Fin 6)=1 by decide,pow_one] at h
  have d₄ : row0P4 g u v (r 0) (r 1)=archiveScalePair η (p 4) := by
    have h:=congrFun deck (4:Fin 6)
    change reducedClockDeck g u v r 4=archiveScalePair (η^markOrder (4:Fin 6)) (p 4) at h
    rwa [read_p4,show markOrder (4:Fin 6)=1 by decide,pow_one] at h
  have p₂ : p 2=row0P2 g u h₀ h₁ := by
    apply scale_pair_cancel liveη
    rw [←d₂,e₀,e₁,p2_scale]
  have p₄ : p 4=row0P4 g u v h₀ h₁ := by
    apply scale_pair_cancel liveη
    rw [←d₄,e₀,e₁,p4_scale]
  have scaled : row0P4 g u v h₀ h₁=archiveScalePair s (row0P4 g u v (r 2) (r 3)) := by
    rw [←ss]
    exact p4_scale g u v s (r 2) (r 3)
  have projected : row0P4 g u v (r 2) (r 3)=
      archiveScalePair η (projectedFourthWitness g u v h₀ h₁) :=
    projected_fourth_exact_peel g u v h₀ h₁ q₀ e₁
  refine ⟨e₁,ss,p₂,?_⟩
  change p 4=archiveScalePair (η*s) (projectedFourthWitness g u v h₀ h₁)
  rw [p₄,scaled,projected,scale_pair_comp,mul_comm s η]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
