module

public import RKCert.ReviewedNative.SDIRK8OpeningCubicTrace
public import RKCert.ReviewedNative.SDIRK8LegendreSignedDefects

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open GradedPathHeight ShiftedWords CubicReads RearRead FrontRead DelayedRatio Opening Interpolation
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- In the nine-edge chart it is enough that the *last two* original
quadratic defects are nonzero. Nothing is assumed about the fourth
reverse site's clock, defect or weight. -/
theorem original_fourth_reverse_weight (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sink : D2 A (F.spine.node 9)≠0) (prior : D2 A (F.spine.node 8)≠0) :
    b (F.spine.node 6)≠0 := by
  let v:=F.u/g
  obtain ⟨_,_,lam,hl,signed,values⟩:=reverse_defects F o lo ng hd (F.ends o lo ng hd) sink
  have hv : beta v≠0:=by
    intro bad
    have eq:=values 1
    change D2 A (F.spine.node 8)/g^2=lam*beta v at eq
    rw [bad,mul_zero] at eq
    exact div_ne_zero prior (pow_ne_zero _ ng) eq
  have vt : g*v=F.u:=by dsimp [v];field_simp
  have factor : rawBeta g F.u=g^2*beta v:=by rw [←vt];unfold rawBeta beta;ring
  have rd:=Frame.original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd)
  exact fourth_weight F.rearChain.window (F.original_rear_laws o lo ng hd)
    (factor.trans_ne (mul_ne_zero (pow_ne_zero _ ng) hv)) hl F.spine.terminal
    (F.spine.edge 8) (F.spine.edge 7) (F.spine.edge 6) (by rw [rd];exact signed _)

end RKResearch.Certified.Graded.DepthNine.Legendre
