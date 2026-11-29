module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The old reverse rows at r and s have respectively only one and
two adjustable earlier ghost taps. The surplus marks are precisely
the completion of the zeroth/first square moment solves. -/
namespace RKResearch.Certified.Graded.DualMoment11.OldGhost

variable {K : Type*} [Field K]

/-- Given the actual compact K0 identity and the first-cubic zero,
the first old two-column moment row has both surplus moments. All
coefficients are normalized by the nonzero old ghost mass. -/
theorem first_surplus
    (r α q B C B1 L : K) (nonR : r≠1) (nonB : B≠0) (non1 : B1≠0)
    (first : C*(B+r-1)-(r-1)*B^2=0)
    (k0 : ((r-1)*q-C)*B1=-(C*(B+r-1)-(r-1)*B^2))
    (cal : L=B+(r^2-1)*C/B) (solved : α+q=B) :
    α*r+q=r*B-C ∧ α*r^2+q=L := by
  have cq : (r-1)*q=C := by
    apply sub_eq_zero.mp
    apply (mul_right_cancel₀ non1 : _)
    rw [k0,first,neg_zero,zero_mul]
  have m2 : α*B=C := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr nonR) : _)
    calc
      _ = (r-1)*((B-q)*B) := by rw [←solved]; ring
      _ = (r-1)*B^2-C*B := by
        calc
          _ = (r-1)*B^2-((r-1)*q)*B := by ring
          _ = _ := by rw [cq]
      _ = (r-1)*C := by
        apply (sub_eq_zero.mp : _)
        calc
          _ = -(C*(B+r-1)-(r-1)*B^2) := by ring
          _ = _ := by rw [first,neg_zero]
  constructor
  · rw [←cq,←solved]; ring
  · rw [cal,←m2,←mul_assoc,mul_div_cancel_right₀ _ nonB,←solved]
    ring

/-- The two-tap square solve on the second old row gives a unique
second moment once the contribution at the fixed ordinary site 1
is specified. Expanding (X-r)(X-s) gives the short surplus formula. -/
theorem second_surplus
    (r s α β q B C L : K)
    (zero : α+β+q=B) (one : α*r+β*s+q=s*B-C)
    (mark : s^2*B-(r+s)*C+(r-1)*(s-1)*q=L) :
    α*r^2+β*s^2+q=L := by
  calc
    _ = (r+s)*(α*r+β*s+q)-r*s*(α+β+q)+(r-1)*(s-1)*q := by ring
    _ = L := by rw [zero,one,←mark]; ring

/-- Actual elimination of the remaining scalar coefficient in the
short squared-diagonal proof. The coefficient at the A3 mark is
forced zero at r, before the Gamma root at s is used. This theorem
takes the exact four-sample polynomial identity evaluated at r,s;
it never infers a marker zero from an approximate root. -/
theorem transfer_second_marker
    (r s D₁ D₂ Γ₁ Γ₂ H₁ H₂ A₁ A₂ δ u η : K)
    (id1 : (r-r)*D₁^2=δ*Γ₁+u*H₁+η*A₁)
    (id2 : (s-r)*D₂^2=δ*Γ₂+u*H₂+η*A₂)
    (Γr : Γ₁=0) (Γs : Γ₂=0) (Hr : H₁=0) (Ds : D₂=0)
    (Ar : A₁≠0) (unit : u≠0) :
    H₂=0 := by
  have e : η*A₁=0 := by simpa [Γr,Hr] using id1.symm
  have et : η=0 := (mul_eq_zero.mp e).resolve_right Ar
  have e2 : u*H₂=0 := by simpa [Ds,Γs,et] using id2.symm
  exact (mul_eq_zero.mp e2).resolve_left unit

end RKResearch.Certified.Graded.DualMoment11.OldGhost

#print axioms RKResearch.Certified.Graded.DualMoment11.OldGhost.first_surplus
#print axioms RKResearch.Certified.Graded.DualMoment11.OldGhost.second_surplus
#print axioms RKResearch.Certified.Graded.DualMoment11.OldGhost.transfer_second_marker
