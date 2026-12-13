module

public import RKCert.ReviewedNative.EndpointCauchy
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A zero-origin midpoint column with constant physical probes is a defect

All probes are actual b-polynomial dot products. This strengthens the
single-coordinate paid-constant Cauchy test to an arbitrary original tree
column, retaining its defect-space membership. -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch Module
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {s p q : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b x : Fin (s+1)→K}

theorem defect_of_constant_probe_at_origin_zero
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (pay : 2*q+1≤p)
    (hx : x∈treeSpace A q) (origin : x 0=0) {c : K}
    (profile : ∀ i : Fin (q+1),probe A b i.val x=c) :
    x∈zeroSpace A q ∧ c=0 :=
  defect_of_constant_probe_at_observed_origin ho pay (o:=0)
    (coeffEval_origin ha q) (fun _ hf => origin_zeroSpace ha q hf)
    hx origin profile

end
end RKResearch.Certified.Graded.Reverse
