module

public import RKCert.ReviewedNative.SDIRK8CutFactorGuard

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals

def groupA : Expr := (.times (.atom d39) (.atom d42))
def groupB : Expr := (.atom d81)
def groupC : Expr := (.times (.atom d24) (.atom d33))
def groupD : Expr := (.times (.atom d5) (.times (.atom d7) (.times (.atom d17) (.atom d28))))

theorem incompatible_of_bezout {K : Type*} [Field K] [CharZero K] (g : K) (p q : Expr)
    (h k : ZP) (u : ℤ) (nonzero : u≠0) (base : ℕ)
    (checked : equalCheck base (.plus (.times (.atom h) p) (.times (.atom k) q)) (.atom [u])=true) :
    ¬(Packing.read g p=0 ∧ Packing.read g q=0) := by
  rintro ⟨p0,q0⟩
  have eq:=eq_of_packed g checked
  change eval h g*Packing.read g p+eval k g*Packing.read g q=(u:K)+g*0 at eq
  rw [p0,q0,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at eq
  exact (Int.cast_ne_zero.mpr nonzero) eq.symm

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
