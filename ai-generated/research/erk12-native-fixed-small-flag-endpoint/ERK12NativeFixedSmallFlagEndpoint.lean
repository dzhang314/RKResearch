module
public import ERK12NativeZeroReadSmallFlagProfile
public import ERK12NativeNonzeroReadSmallFlagProfile
public import ERK12NativeFixedCompletionJacobi

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- For either small fully supported exact flag, determine the
shift clock before using any sign on the fixed model grid. -/
theorem fixed_full_support_small_flag_shift_endpoint
    {M : Finset K} (five : M.card=5) (model : ∀ x∈M,originalLobattoClockD x=0)
    (off : ∀ x∈M,x≠0 ∧ x≠1)
    {a : K} {z : K→K} {s : ℕ} (hs : 1≤s ∧ s≤2)
    (nz : ∀ x∈M,z x≠0) (F : AnchoredDerivativeFamily M a z s) : a=0 ∨ a=1 := by
  let D := fixedCompletionD (K:=K)
  have root (x : K) (xm : x∈M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  by_cases vis : ∃ i : ℕ,i<s ∧ (F.liftPoly ((X:K[X])^i)).coeff 4≠0
  · obtain ⟨i,ilt,value⟩ := vis
    obtain ⟨eq,_,_,_,_,_,_,_,_⟩ :=
      nonzero_read_small_scalar_flag_profile five D fixed_completion_D_monic fixed_completion_D_degree root
        off (fun x xm=>fixed_completion_D_simple x (root x xm))
        (fun x xm=>fixed_completion_Jacobi_read x (root x xm)) hs nz F i ilt value
    exact Or.inr eq
  · have all (j : ℕ) (jl : j<s) : (F.liftPoly ((X:K[X])^j)).coeff 4=0 := by
      by_contra visible
      exact vis ⟨j,jl,visible⟩
    obtain ⟨eq,_,_,_,_,_,_⟩ := zero_read_small_scalar_flag_profile five D
      fixed_completion_D_monic fixed_completion_D_degree root hs
      (fun x xm=>⟨(off x xm).1,nz x xm⟩) F all
    exact Or.inl eq

#print axioms fixed_full_support_small_flag_shift_endpoint
end
end RKResearch.Certified.Graded.ERK12
end
