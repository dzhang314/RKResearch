module

/-!
Core denominator receipts for the nine first taps of the three literal
scalar triples in the exhaustive fixed-remainder classification.
The continuous height estimate and integer sieve are separate.
-/@[expose] public section
namespace RKResearch.Certified.DIRK12InternalThirteenGlobalTaps

-- Each triple is (first tap numerator, denominator, unpaid divisor).
def data : List (Int × Nat × Nat) :=
  [(-1432,766117,69647),(12420,766117,69647),(-1037448,69647,69647),
   (-2973,17800768,278137),(23693472,278137,278137),(-25411914297,445019200,278137),
   (-15,276784,17299),(89667,17299,17299),(-28672,17299,17299)]

def receipts (k : Fin 9) : Prop :=
  let (n,d,q) := data[k.val]!
  q>1 ∧ Nat.gcd q 479001600=1 ∧ d%q=0 ∧ n%(Int.ofNat q)≠0

instance (k : Fin 9) : Decidable (receipts k) := by
  unfold receipts
  infer_instance

theorem no_paid_first : ∀ k : Fin 9, receipts k := by decide

end RKResearch.Certified.DIRK12InternalThirteenGlobalTaps
#print axioms RKResearch.Certified.DIRK12InternalThirteenGlobalTaps.no_paid_first
