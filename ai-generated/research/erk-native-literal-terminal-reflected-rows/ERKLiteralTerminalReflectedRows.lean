module

public import ERKLiteralOneTerminalCopy
public import RKCert.ReviewedNative.ReverseFlag

@[expose] public section

/-! # Exact reflected functionals in a literal terminal-copy fold -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
variable {A : Matrix (Fin (n+1)) (Fin (n+1)) K}

/-- The actual reflected clock of a strict literal prefix is the
restriction of the original clock, after retaining the same rows. -/
theorem literal_prefix_reflected_clock (st : ∀ i j,i≤j → A i j=0) (i : Fin n) :
    reflectedClock (prefixMatrix A (Nat.le_succ n)) i=reflectedClock A i.castSucc := by
  have q := Φ_prefix st (Nat.le_succ n) (.leaf ◂ .leaf)
  have c : nodes (prefixMatrix A (Nat.le_succ n))=prefixRestrict (Nat.le_succ n) (nodes A) := by
    simpa only [Φ,one_mul] using q
  change 1-nodes (prefixMatrix A (Nat.le_succ n)) i=1-nodes A i.castSucc
  rw [c]
  rfl

private theorem weighted_pow_diag {m : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (w v : Fin m→K) (k : ℕ) :
    row (reflectedStageWeight A w k) v=row w (diag (fun i=>(reflectedClock A i)^k) v) := by
  simp only [row_apply,dotProduct,reflectedStageWeight,diag_apply,mul_assoc]

/-- Folding a genuine same-clock terminal copy commutes with every
nonnegative reflected clock power in the output weights. -/
theorem literalTerminalFold_reflected_weight
    (st : ∀ i j,i≤j → A i j=0) (x : Fin n) (b : Fin (n+1)→K)
    (echo : nodes A (Fin.last n)=nodes A x.castSucc) (k : ℕ) (u : Fin n→K) :
    row (reflectedStageWeight (prefixMatrix A (Nat.le_succ n)) (literalTerminalFold x b) k) u=
      row (reflectedStageWeight A b k) (literalTerminalCopy x u) := by
  rw [weighted_pow_diag,weighted_pow_diag,literalTerminalFold_read]
  have move : (fun j=>(reflectedClock (prefixMatrix A (Nat.le_succ n)) j)^k)=
      prefixRestrict (Nat.le_succ n) (fun j=>(reflectedClock A j)^k) := by
    funext i
    exact congrArg (fun y : K=>y^k) (literal_prefix_reflected_clock st i)
  have one : (fun j=>(reflectedClock A j)^k) (Fin.last n)=
      (fun j=>(reflectedClock A j)^k) x.castSucc := by
    change ((1:K)-nodes A (Fin.last n))^k=((1:K)-nodes A x.castSucc)^k
    rw [echo]
  rw [move,literalTerminalCopy_diag x one]

/-- Evaluation of a reflected row in its usual normalized form. -/
theorem reflected_stage_row_advance_read {m : ℕ} (D : Matrix (Fin m) (Fin m) K)
    (w v : Fin m→K) (k : ℕ) :
    row (reflectedStageRow D w k) v=
      ((k+1:ℕ):K)*row (reflectedStageWeight D w k) (mat D v)-
        row (reflectedStageWeight D w (k+1)) v := by
  simp only [reflectedStageRow_pair,reflectedProbe,pow_zero,mul_one,mat_apply]

/-- The exact reflected row loses only the one true terminal
advance discrepancy. This computes a comparison, not ordinary
higher order in the retained prefix. -/
theorem literalTerminalFold_reflected_row_difference
    (st : ∀ i j,i≤j → A i j=0) (x : Fin n) (b : Fin (n+1)→K)
    (echo : nodes A (Fin.last n)=nodes A x.castSucc) (k : ℕ) (u : Fin n→K) :
    let B := prefixMatrix A (Nat.le_succ n)
    let w := literalTerminalFold x b
    row (reflectedStageRow A b k) (literalTerminalCopy x u)-row (reflectedStageRow B w k) u=
      ((k+1:ℕ):K)*reflectedStageWeight A b k (Fin.last n)*row (literalTerminalDiscrepancy A x) u := by
  let B := prefixMatrix A (Nat.le_succ n)
  let w := literalTerminalFold x b
  let S := literalTerminalCopy (K:=K) x
  change row (reflectedStageRow A b k) (S u)-row (reflectedStageRow B w k) u=_
  rw [reflected_stage_row_advance_read,reflected_stage_row_advance_read]
  have adv := literalTerminalCopy_advance st x u
  change mat A (S u)=S (mat B u)+row (literalTerminalDiscrepancy A x) u • coordinate (K:=K) (Fin.last n) at adv
  rw [adv,map_add,map_smul,smul_eq_mul,row_coordinate]
  have pa : row (reflectedStageWeight B w k) (mat B u)=
      row (reflectedStageWeight A b k) (S (mat B u)) :=
    literalTerminalFold_reflected_weight st x b echo k (mat B u)
  have pb : row (reflectedStageWeight B w (k+1)) u=
      row (reflectedStageWeight A b (k+1)) (S u) :=
    literalTerminalFold_reflected_weight st x b echo (k+1) u
  rw [pa,pb]
  ring

#print axioms literal_prefix_reflected_clock
#print axioms literalTerminalFold_reflected_weight
#print axioms reflected_stage_row_advance_read
#print axioms literalTerminalFold_reflected_row_difference

end
end RKResearch.Certified.Graded.Reverse
