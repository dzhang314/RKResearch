module
public import ERK12NativeAnchoredDerivativeFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
variable {K : Type*} [Field K]

/-- A genuinely nonzero top read forces the polynomial voltage
ratio R=u*/z of degree at most s+1. Everything is evaluated on
the actual five numerical model clocks. -/
theorem nonzero_anchored_read_gives_multiplier
    {M : Finset K} (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (Ddeg : D.natDegree=5) (root : ∀ x∈M,D.eval x=0)
    {a : K} {z : K→K} {s : ℕ} (F : AnchoredDerivativeFamily M a z s)
    (x0 : ∀ x∈M,x≠0)
    (j : ℕ) (js : j<s) (active : (F.liftPoly ((X:K[X])^j)).coeff 4≠0) :
    ∃ R : K[X],R.natDegree≤s+1 ∧ ∀ x∈M,R.eval x*z x=x^2*D.derivative.eval x := by
  let P : K[X] := X^j
  let k := (F.liftPoly P).coeff 4
  have k0 : k≠0 := active
  have pd : P.natDegree≤s := by rw [show P.natDegree=j from natDegree_X_pow _]; omega
  have xp : ((X:K[X])*P).natDegree≤s := by
    change ((X:K[X])*X^j).natDegree≤s
    rw [←pow_succ',natDegree_X_pow]
    omega
  let R := C k⁻¹*((X-C a)*P+X*F.derivPoly P-F.derivPoly (X*P))
  have D1 : ((X-C a)*P).natDegree≤s := by
    have d := natDegree_mul_le (p:=X-C a) (q:=P)
    rw [natDegree_X_sub_C,show P.natDegree=j from natDegree_X_pow _] at d
    omega
  have D2 : ((X:K[X])*F.derivPoly P).natDegree≤s+1 := by
    have d := natDegree_mul_le (p:=(X:K[X])) (q:=F.derivPoly P)
    rw [natDegree_X] at d
    have e := F.derivDegree P pd
    omega
  have D3 : (F.derivPoly (X*P)).natDegree≤s := F.derivDegree _ xp
  refine ⟨R,?_,fun x hx=>?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_add_le_of_degree_le (D1.trans (Nat.le_succ _)) D2) (D3.trans (Nat.le_succ _))
  · have comm := anchored_family_clock_commutator five D mon Ddeg root F x0 P pd xp hx
    apply mul_left_cancel₀ k0
    calc
      _ = z x*((x-a)*P.eval x+x*(F.derivPoly P).eval x-(F.derivPoly (X*P)).eval x) := by
        simp only [R,eval_mul,eval_C,eval_add,eval_sub,eval_X]
        field_simp [k0]
      _ = k*(x^2*D.derivative.eval x) := by
        change z x*(F.derivPoly (X*P)).eval x=
          x*(z x*(F.derivPoly P).eval x)+(x-a)*z x*P.eval x-
          k*(x^2*D.derivative.eval x) at comm
        linear_combination -comm

#print axioms nonzero_anchored_read_gives_multiplier
end RKResearch.Certified.Graded.ERK12
end
