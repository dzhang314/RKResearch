module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentGammaMem
public import RKCert.ReviewedNative.SDIRK8NineOriginalNoVerticalEnd
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The independently checked original nonvertical-end theorem
discharges the two opposite-scale guards. This wrapper is separate
because the historical guarded-one/two proof has a large closure;
the direct reciprocal valuation calculation does not depend on it. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open DelayedRatio CubicReads GradedPathHeight ShiftedWords

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_clean_gamma_mem (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (U : T) (uvalue : (U:K)=F.t/g)
    (orientation : IsLocalRing.residue T U=559) (hp : (1031:IsLocalRing.ResidueField T)=0) :
    g∈T := by
  have walk : ∃j,Steps (edgeMatrix A g) b 9 j:=
    ⟨F.spine.node 0,F.spine.node 1,F.spine.edge 0,F.spine.node 2,F.spine.edge 1,
      F.spine.node 3,F.spine.edge 2,F.spine.node 4,F.spine.edge 3,
      F.spine.node 5,F.spine.edge 4,F.spine.node 6,F.spine.edge 5,
      F.spine.node 7,F.spine.edge 6,F.spine.node 8,F.spine.edge 7,
      F.spine.node 9,F.spine.edge 8,F.spine.terminal⟩
  obtain ⟨_t1,u1,_t2,u2⟩:=
    RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.no_vertical_end_on_nine_edges o F.width.le lo ng hd walk F
  have n1 : F.u/g-1≠0:=by
    intro gone
    apply u1
    simpa only [one_mul] using (div_eq_iff ng).mp (sub_eq_zero.mp gone)
  have n2 : F.u/g-2≠0:=by
    intro gone
    exact u2 ((div_eq_iff ng).mp (sub_eq_zero.mp gone))
  exact actual_clean_gamma_mem_of_scales F o lo ng hd clean sourceOnly opposite n1 n2 T U uvalue orientation hp

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
