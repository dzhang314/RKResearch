module

public import RKCert.ReviewedNative.SDIRK8NinthClockSlots

@[expose] public section
/-! A single original-field local rule covers a literal nonzero remainder,
a forced linear clock, or both branches of a true bilinear split.
An explicit Bezout multiplier makes the leading scalar a unit at every
root in every characteristic-zero extension. -/
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

structure Rule where
  t : Tri ZP
  a : Axis
  b : Axis
  c : Axis
  pivot : ZP
  inverse : ZP
  unit : ℤ

def Rule.mass (u : Rule) : ℤ := u.a.newScale*u.b.newScale*u.c.newScale
def Rule.equal (u : Rule) (i j k : Bool) : Expr :=
  .minus (.coeff u.mass (Circuit.tr (onTri Expr.atom u.t) (u.a.u i) (u.b.u j) (u.c.u k)))
    (.times (.times (.times (.atom u.pivot) (u.a.v i)) (u.b.v j)) (u.c.v k))
def Rule.live (u : Rule) : Expr := .minus (.times (.atom u.inverse) (.atom u.pivot)) (atomZ u.unit)

def smallRadix : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639936

def Rule.checked (u : Rule) := (decide (u.unit≠0) && decodedCheck smallRadix 48 u.live d9) &&
  decide (∀ i j k : Bool,decodedCheck smallRadix 48 (u.equal i j k) d9=true)

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem tensor_expr (g : K) (t : Tri ZP) (a b k : Pair Expr) :
    Packing.read g (Circuit.tr (onTri Expr.atom t) a b k)=
    (onTri (fun p:ZP=>eval p g) t).eval (onPair (Packing.read g) a)
      (onPair (Packing.read g) b) (onPair (Packing.read g) k) := by
  rfl

theorem Rule.sound (u : Rule) (ok : u.checked=true) (g x y z : K) (root : eval d9 g=0)
    (pa : u.a.paid g x) (pb : u.b.paid g y) (pc : u.c.paid g z)
    (h : (onTri (fun p:ZP=>eval p g) u.t).eval ⟨x,1⟩ ⟨y,1⟩ ⟨z,1⟩=0) :
    u.a.next g x ∨ u.b.next g y ∨ u.c.next g z := by
  have check:=Bool.and_eq_true_iff.mp ok
  have first:=Bool.and_eq_true_iff.mp check.1
  have tc:=of_decide_eq_true check.2
  have un : u.unit≠0 := of_decide_eq_true first.1
  have equation:=read_eq_zero_of_decoded g root first.2
  have np : eval u.pivot g≠0 := by
    intro p
    change eval u.inverse g*eval u.pivot g-((u.unit:K)+g*0)=0 at equation
    have zero : (u.unit:K)=0 := by simpa [p] using equation
    exact (Int.cast_ne_zero.mpr un) zero
  have coefficients (i j k : Bool) := read_eq_zero_of_decoded g root (tc i j k)
  have eq:=linear_factors (onTri (fun p:ZP=>eval p g) u.t)
    (fun i=>onPair (Packing.read g) (u.a.u i)) (fun i=>onPair (Packing.read g) (u.b.u i))
    (fun i=>onPair (Packing.read g) (u.c.u i)) (fun i=>Packing.read g (u.a.v i))
    (fun i=>Packing.read g (u.b.v i)) (fun i=>Packing.read g (u.c.v i))
    (u.mass:K) (eval u.pivot g) x y z (fun i j k=>by
      have f:=sub_eq_zero.mp (coefficients i j k)
      simpa only [Rule.equal,Packing.read,tensor_expr] using f)
  rw [original_axis u.a g x pa,original_axis u.b g y pb,original_axis u.c g z pc,
    original_zero _ _ _ h,mul_zero] at eq
  have rest := eq.symm
  simp only [mul_eq_zero,or_assoc] at rest
  rcases rest with z0|z0|z0|z0
  · exact False.elim (np z0)
  · exact Or.inl ((next_axis u.a g x).mp z0)
  · exact Or.inr (Or.inl ((next_axis u.b g y).mp z0))
  · exact Or.inr (Or.inr ((next_axis u.c g z).mp z0))

end RKResearch.Certified.Graded.IntegralWord.LocalRead
