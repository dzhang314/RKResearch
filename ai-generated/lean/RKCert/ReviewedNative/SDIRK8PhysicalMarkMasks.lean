module

public import RKCert.ReviewedNative.GradedIntegralWordHoles

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord
open ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

/-! Exact list equalities before evaluation. The check is a symbolic list with
independent field-valued marks, not a numerical specialization of clocks. -/

theorem mask0_0 (g : K) : scaleRead 7 g [] []=v0 g := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_3 (g u0 : K) : scaleRead 7 g [] [(3,u0)]=v1 g 2 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_4 (g u0 : K) : scaleRead 7 g [] [(4,u0)]=v1 g 3 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_5 (g u0 : K) : scaleRead 7 g [] [(5,u0)]=v1 g 4 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_6 (g u0 : K) : scaleRead 7 g [] [(6,u0)]=v1 g 5 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_0 (g u0 : K) : scaleRead 7 g [(1,u0)] []=v1 g 1 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask2_0 (g u0 : K) : scaleRead 7 g [(2,u0)] []=v1 g 2 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask3_0 (g u0 : K) : scaleRead 7 g [(3,u0)] []=v1 g 3 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask4_0 (g u0 : K) : scaleRead 7 g [(4,u0)] []=v1 g 4 ⟨u0,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_34 (g u0 u1 : K) : scaleRead 7 g [] [(3,u0),(4,u1)]=v2 g 2 3 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_35 (g u0 u1 : K) : scaleRead 7 g [] [(3,u0),(5,u1)]=v2 g 2 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_36 (g u0 u1 : K) : scaleRead 7 g [] [(3,u0),(6,u1)]=v2 g 2 5 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_45 (g u0 u1 : K) : scaleRead 7 g [] [(4,u0),(5,u1)]=v2 g 3 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_46 (g u0 u1 : K) : scaleRead 7 g [] [(4,u0),(6,u1)]=v2 g 3 5 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask0_56 (g u0 u1 : K) : scaleRead 7 g [] [(5,u0),(6,u1)]=v2 g 4 5 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_3 (g u0 u1 : K) : scaleRead 7 g [(1,u0)] [(3,u1)]=v2 g 1 2 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_4 (g u0 u1 : K) : scaleRead 7 g [(1,u0)] [(4,u1)]=v2 g 1 3 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_5 (g u0 u1 : K) : scaleRead 7 g [(1,u0)] [(5,u1)]=v2 g 1 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_6 (g u0 u1 : K) : scaleRead 7 g [(1,u0)] [(6,u1)]=v2 g 1 5 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask12_0 (g u0 u1 : K) : scaleRead 7 g [(1,u0),(2,u1)] []=v2 g 1 2 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask13_0 (g u0 u1 : K) : scaleRead 7 g [(1,u0),(3,u1)] []=v2 g 1 3 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask14_0 (g u0 u1 : K) : scaleRead 7 g [(1,u0),(4,u1)] []=v2 g 1 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask2_4 (g u0 u1 : K) : scaleRead 7 g [(2,u0)] [(4,u1)]=v2 g 2 3 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask2_5 (g u0 u1 : K) : scaleRead 7 g [(2,u0)] [(5,u1)]=v2 g 2 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask2_6 (g u0 u1 : K) : scaleRead 7 g [(2,u0)] [(6,u1)]=v2 g 2 5 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask23_0 (g u0 u1 : K) : scaleRead 7 g [(2,u0),(3,u1)] []=v2 g 2 3 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask24_0 (g u0 u1 : K) : scaleRead 7 g [(2,u0),(4,u1)] []=v2 g 2 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask3_5 (g u0 u1 : K) : scaleRead 7 g [(3,u0)] [(5,u1)]=v2 g 3 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask3_6 (g u0 u1 : K) : scaleRead 7 g [(3,u0)] [(6,u1)]=v2 g 3 5 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask34_0 (g u0 u1 : K) : scaleRead 7 g [(3,u0),(4,u1)] []=v2 g 3 4 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask4_6 (g u0 u1 : K) : scaleRead 7 g [(4,u0)] [(6,u1)]=v2 g 4 5 ⟨u0,1⟩ ⟨u1,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_34 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0)] [(3,u1),(4,u2)]=v3 g 1 2 3 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_35 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0)] [(3,u1),(5,u2)]=v3 g 1 2 4 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_36 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0)] [(3,u1),(6,u2)]=v3 g 1 2 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_45 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0)] [(4,u1),(5,u2)]=v3 g 1 3 4 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_46 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0)] [(4,u1),(6,u2)]=v3 g 1 3 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask1_56 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0)] [(5,u1),(6,u2)]=v3 g 1 4 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask12_4 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0),(2,u1)] [(4,u2)]=v3 g 1 2 3 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask12_5 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0),(2,u1)] [(5,u2)]=v3 g 1 2 4 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask12_6 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0),(2,u1)] [(6,u2)]=v3 g 1 2 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask13_5 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0),(3,u1)] [(5,u2)]=v3 g 1 3 4 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask13_6 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0),(3,u1)] [(6,u2)]=v3 g 1 3 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask14_6 (g u0 u1 u2 : K) : scaleRead 7 g [(1,u0),(4,u1)] [(6,u2)]=v3 g 1 4 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask2_45 (g u0 u1 u2 : K) : scaleRead 7 g [(2,u0)] [(4,u1),(5,u2)]=v3 g 2 3 4 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask2_46 (g u0 u1 u2 : K) : scaleRead 7 g [(2,u0)] [(4,u1),(6,u2)]=v3 g 2 3 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask2_56 (g u0 u1 u2 : K) : scaleRead 7 g [(2,u0)] [(5,u1),(6,u2)]=v3 g 2 4 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask23_5 (g u0 u1 u2 : K) : scaleRead 7 g [(2,u0),(3,u1)] [(5,u2)]=v3 g 2 3 4 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask23_6 (g u0 u1 u2 : K) : scaleRead 7 g [(2,u0),(3,u1)] [(6,u2)]=v3 g 2 3 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask24_6 (g u0 u1 u2 : K) : scaleRead 7 g [(2,u0),(4,u1)] [(6,u2)]=v3 g 2 4 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask3_56 (g u0 u1 u2 : K) : scaleRead 7 g [(3,u0)] [(5,u1),(6,u2)]=v3 g 3 4 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

theorem mask34_6 (g u0 u1 u2 : K) : scaleRead 7 g [(3,u0),(4,u1)] [(6,u2)]=v3 g 3 4 5 ⟨u0,1⟩ ⟨u1,1⟩ ⟨u2,1⟩ := by
  rw [read_as_flow]
  exact congrArg (fun ws=>flow g ws 0) (by rfl)

end RKResearch.Certified.Graded.IntegralWord
