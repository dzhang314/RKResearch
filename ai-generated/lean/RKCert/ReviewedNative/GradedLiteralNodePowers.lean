module

public import RKCert.ReviewedNative.GradedAbscissaPowerReads

@[expose] public section
namespace RKResearch.Certified.MomentWindow
variable {K : Type*} [Field K]

/-- A fixed left-to-right spelling for the short field-valued power
recurrence, independent of the implementation of the field power. -/
def nodePower (x : K) : ℕ→K
  | 0=>1
  | k+1=>nodePower x k*x

theorem nodePower_eq (x : K) (k : ℕ) : nodePower x k=x^k := by
  induction k with
  | zero=>simp [nodePower]
  | succ k ih=>rw [nodePower,ih,pow_succ]

theorem linear_from_node (x : K) (p : List K) :
    eval x p=read (nodePower x) 0 p := by
  rw [linear_from_powers]
  exact congrArg (fun f=>read f 0 p) (funext fun k=>(nodePower_eq x k).symm)

end RKResearch.Certified.MomentWindow
