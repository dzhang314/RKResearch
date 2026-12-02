module

public import Init

/-! Two residual Gram determinants of actual lifted two-site fibre tests. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ZeroBetaFifthOn
def gram (a b c u v s : Int) : Int := (a*c-b*b)*s-c*u*u+2*b*u*v-a*v*v
theorem gram263 : (gram 235 32 43 107 79 167) % 263 = 215 ∧ (215 : Int) % 263 ≠ 0 := by decide
theorem gram457 : (gram 404 360 325 326 304 410) % 457 = 171 ∧ (171 : Int) % 457 ≠ 0 := by decide
end RKCert.Portable.SDIRK9ZeroBetaFifthOn
end
