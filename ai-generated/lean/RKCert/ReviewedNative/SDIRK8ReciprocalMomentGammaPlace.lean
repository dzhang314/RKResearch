module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPlace
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentGammaMem
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The original clean profile has a 1031-oriented place at which
the actual diagonal is integral. The choice is legitimate even in
a transcendental ambient field. The two exact scale guards remain
separate from the place construction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open DelayedRatio CubicReads

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_clean_gamma_integral_place_of_scales (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (n1 : F.u/g-1≠0) (n2 : F.u/g-2≠0) :
    ∃ (T : ValuationSubring K) (U : T), (U:K)=F.t/g ∧
      IsLocalRing.residue T U=559 ∧ (1031:IsLocalRing.ResidueField T)=0 ∧ g∈T := by
  have eq : (F.t/g)^2=1+2*(F.t/g):=by
    unfold beta at clean
    linear_combination -clean
  obtain ⟨T,U,v,r,hp⟩:=clean_1031_place (F.t/g) eq
  exact ⟨T,U,v,r,hp,actual_clean_gamma_mem_of_scales F o lo ng hd clean sourceOnly opposite n1 n2 T U v r hp⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
