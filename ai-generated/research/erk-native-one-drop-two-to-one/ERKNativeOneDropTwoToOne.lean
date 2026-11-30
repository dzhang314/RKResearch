module
public import Init
import Init.Omega

@[expose] public section
namespace RKResearch.Certified.Graded

/-- If an integer size can decrease by at most one at each step,
going from at least two to at most one crosses the exact 2→1
step. No monotone-increase restriction is required. -/
theorem nat_one_drop_crosses_two_to_one (g : Nat → Nat) (n : Nat)
    (step : ∀ j, j < n → g j ≤ g (j+1)+1) (start : 2 ≤ g 0) (finish : g n ≤ 1) :
    ∃ k, k < n ∧ g k=2 ∧ g (k+1)=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases before : g n ≤ 1
    · obtain ⟨k,lt,now,after⟩ := ih (fun j hj=>step j (by omega)) before
      exact ⟨k,by omega,now,after⟩
    · have bound := step n (Nat.lt_succ_self n)
      exact ⟨n,Nat.lt_succ_self n,by omega,by omega⟩

#print axioms nat_one_drop_crosses_two_to_one

end RKResearch.Certified.Graded
end
