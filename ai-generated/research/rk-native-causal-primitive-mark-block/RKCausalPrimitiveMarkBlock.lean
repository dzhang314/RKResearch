module

public import RKPaidPhysicalPrimitiveSite
public import RKFormalPrimitiveMarkKernel
public import RKCert.ReviewedNative.ClockHeadFibers

@[expose] public section

/-! # Exact consecutive marks on an original causal row -/
namespace RKResearch.Certified.Graded
open RKResearch Polynomial NativeMoments
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A block of consecutive available original clock marks detects
the scalar factor of a pure-vector model. The model can already
contain a power of the ordinary clock; its grade is accounted for
separately from the genuinely available rooted grades of the
marked stage vectors. -/
theorem causal_primitive_mark_block_detect
    {s m d t l : ℕ} {A : Matrix (Fin s) (Fin s) K}
    (strict : ∀ i j,i≤j → A i j=0) {j : Fin s} (nz : nodes A j≠0)
    {v u : Fin s→K} {P : K[X]} (pd : P.natDegree≤d)
    (bound : t+l+2*d≤m)
    (paid : ∀ k : Fin (d+1), ((diag (nodes A))^(l+k.val)) (v+u)∈zeroSpace A m)
    (before : ∀ (k : Fin (d+1)) i, i<j →
      ((diag (nodes A))^(l+k.val)) (evalNodes A (X^t*P)-v-u) i=0)
    (pure : ∀ f∈zeroSpace A (m+1),f j=0) : P=0 := by
  let D := diag (nodes A)
  let z := evalNodes A (X^t*P)-v-u
  apply primitive_shifted_marks_detect_at pd nz (t+l)
  intro k
  let e := l+k.val
  have et : t+l+k.val=e+t := by dsimp [e]; omega
  rw [et]
  have deg : (X^(e+t)*P).natDegree≤m :=
    (natDegree_mul_le_of_le (by rw [natDegree_X_pow] : (X^(e+t):K[X]).natDegree≤e+t)
      pd).trans (by have := k.isLt; dsimp [e]; omega)
  have modelEq : evalNodes A (X^(e+t)*P)=(D^e) (evalNodes A (X^t*P)) := by
    ext i
    simp only [evalNodes_apply,eval_mul,eval_pow,eval_X,D,HeadFiber.clock_power_value,
      pow_add,mul_assoc]
  have model : (D^e) z-evalNodes A (X^(e+t)*P)∈zeroSpace A m := by
    have split : (D^e) z-evalNodes A (X^(e+t)*P)=-((D^e) (v+u)) := by
      rw [modelEq]
      simp only [z,map_sub,map_add]
      abel
    rw [split]
    exact (zeroSpace A m).neg_mem (paid k)
  exact paid_causal_primitive_zero strict deg model (before k) pure

#print axioms causal_primitive_mark_block_detect

end
end RKResearch.Certified.Graded
