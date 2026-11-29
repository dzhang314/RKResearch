module

public import RKCert.ReviewedNative.DIRK11RealLiteralEndpoint
public import RKCert.UniformDIRK
public import RKCert.ReviewedOrderBridge
public import RKCert.ReviewedNative.StagePadding

@[expose] public section

/-! Pair the actual real thirteen-stage witness with the existing
uniform full-rooted lower bound. Exactness remains true at each
admissible greater physical width by zero-stage padding. -/
namespace RKResearch.Certified

open StagePadding
open scoped Matrix

theorem dirk_order_eleven_real_stage_floor {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    {b : Fin s→ℝ} (ha : A.IsLowerTriangular) (hw : RKResearch.HasOrder 11 A b) :
    13≤s := by
  exact RKCert.dirk_floor_ring (fun _ _ h => ha h)
    ((RKCert.ReviewedOrderBridge.hasOrder_iff A b 11).1 hw) (by decide)

theorem dirk_order_eleven_real_exact_width_iff (s : ℕ) :
    (∃ A : Matrix (Fin s) (Fin s) ℝ, ∃ b : Fin s→ℝ,
      A.IsLowerTriangular ∧ RKResearch.HasOrder 11 A b ∧ ¬RKResearch.HasOrder 12 A b) ↔
    13≤s := by
  constructor
  · rintro ⟨A,b,ha,hw,_⟩
    exact dirk_order_eleven_real_stage_floor ha hw
  · intro h
    obtain ⟨A,b,ha,hw,hn⟩ := Graded.DualMoment11.FourSample.Physical13.exists_real_dirk11_exact
    exact ⟨zeroPadMatrix A s,zeroPadVec b s,(zeroPadMatrix_lower_iff h).2 ha,
      (hasOrder_zeroPad_iff h).2 hw,fun bad => hn ((hasOrder_zeroPad_iff h).1 bad)⟩

theorem dirk_order_eleven_real_stage_minimum :
    IsLeast {s : ℕ | ∃ A : Matrix (Fin s) (Fin s) ℝ, ∃ b : Fin s→ℝ,
      A.IsLowerTriangular ∧ RKResearch.HasOrder 11 A b} 13 := by
  constructor
  · obtain ⟨A,b,ha,hw,_⟩ := Graded.DualMoment11.FourSample.Physical13.exists_real_dirk11_exact
    exact ⟨A,b,ha,hw⟩
  · intro s hs
    obtain ⟨A,b,ha,hw⟩ := hs
    exact dirk_order_eleven_real_stage_floor ha hw

end RKResearch.Certified

#print axioms RKResearch.Certified.dirk_order_eleven_real_stage_floor
#print axioms RKResearch.Certified.dirk_order_eleven_real_exact_width_iff
#print axioms RKResearch.Certified.dirk_order_eleven_real_stage_minimum
