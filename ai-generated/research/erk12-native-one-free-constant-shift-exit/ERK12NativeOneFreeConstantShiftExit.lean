module
public import ERK12NativeOneFreeTwoPaidInputs
public import ERK12NativeAnchoredScalarAdvance
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The exact constant-plus-one-free shifted room is impossible.
The two paid inputs are the weighted constant and the literal
free cardinal. Its nonzero output scalar is earned by an
off-diagonal primitive, including when a proposed shift is a node. -/
theorem fixed_one_free_constant_forward_shift_false
    (M : Finset K) (five : M.card=5) (model : ∀ x∈M,originalLobattoClockD x=0)
    (x0 : ∀ x∈M,x≠0)
    {γ a : K} (γM : γ∈M) (z : K→K)
    (live : ∀ x∈M,x≠γ → z x≠0)
    (forward : ∀ f P : K[X],f.natDegree≤5 → f.eval 0=0 → P.natDegree≤0 →
      (∀ x∈M,x≠γ → f.eval x=z x*P.eval x) →
      ∃ Q : K[X],Q.natDegree≤0 ∧
        ∀ x∈M,x≠γ → (primitive f).eval x=(x-a)*z x*Q.eval x) : False := by
  let f := anchoredGridInput M z 1
  let g := cardinalInput γ
  have fd : f.natDegree≤5 := anchored_grid_input_degree M five z _
  have f0 : f.eval 0=0 := anchored_grid_input_zero M z _
  have gd : g.natDegree≤5 := cardinal_input_degree _
  have g0 : g.eval 0=0 := cardinal_input_anchored _
  have fval (x : K) (xm : x∈M) : f.eval x=z x := by
    have h := anchored_grid_input_val M z (1:K[X]) xm (x0 x xm)
    simpa only [eval_one,mul_one] using h
  have gval (x : K) (xm : x∈M) (xg : x≠γ) : g.eval x=0 :=
    cardinal_input_other_zero γ x xg (model γ γM) (model x xm)
  obtain ⟨P,Pd,paidF⟩ := forward f 1 fd f0 (by simp) (fun x xm _=>by
    rw [fval x xm,eval_one,mul_one])
  obtain ⟨Q,Qd,paidG⟩ := forward g 0 gd g0 (by simp) (fun x xm xg=>by
    rw [gval x xm xg,eval_zero,mul_zero])
  have const (p : K[X]) (d : p.natDegree≤0) (x : K) : p.eval x=p.coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (Nat.le_antisymm d (Nat.zero_le _))]
    rw [eval_C]
  have B0 : Q.coeff 0≠0 := by
    intro bad
    obtain ⟨x,xm,off⟩ := Finset.exists_mem_ne (show 1<M.card by omega) γ
    have h := paidG x xm off
    rw [const Q Qd x,bad,mul_zero] at h
    exact cardinal_input_primitive_nonzero γ x (model γ γM) (model x xm) h
  apply one_free_two_paid_inputs_false M five model γM a f g fd gd f0 g0
    (fun x xm xg=>by rw [fval x xm]; exact live x xm xg)
    gval (P.coeff 0) (Q.coeff 0) B0
  · intro x xm off
    rw [paidF x xm off,const P Pd x,fval x xm]
    ring
  · intro x xm off
    rw [paidG x xm off,const Q Qd x,fval x xm]
    ring

#print axioms fixed_one_free_constant_forward_shift_false
end
end RKResearch.Certified.Graded.ERK12
end
