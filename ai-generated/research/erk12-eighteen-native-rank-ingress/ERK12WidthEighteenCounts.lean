module
public import Init.Omega

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

/-- The actual forward surplus, strict increment and backward budget
leave these three pairs, without a support or real-sign premise. -/
theorem measured_pure_pairs {f5 f6 : Nat} (five : 5≤f5)
    (grow : f5+1≤f6) (cap : f6≤7) :
    (f5=5 ∧ f6=6) ∨ (f5=5 ∧ f6=7) ∨ (f5=6 ∧ f6=7) := by
  omega

theorem no_weighted_kernel_sizes {f5 f6 : Nat} (five : 5≤f5)
    (grow : f5+1≤f6) (dual : f5+f6≤11) :
    f5=5 ∧ f6=6 := by
  omega

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
