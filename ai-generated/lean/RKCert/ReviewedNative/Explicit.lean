module

public import RKResearch.ERK

public section

/-! Native explicit stage floor using the reviewed ERK theorem. -/

namespace RKResearch.Certified

open FiniteRootedTree
open scoped Matrix

variable {R : Type*} [CommSemiring R] {s : ℕ}

/-- A tall tree has zero weight at a stage with too few available earlier rows. -/
theorem phi_tallTree_eq_zero {A : Matrix (Fin s) (Fin s) R}
    (ha : ∀ i j : Fin s, i ≤ j → A i j = 0) (n : ℕ+) (i : Fin s)
    (hi : i.val + 1 < (n : ℕ)) : Φ (tallTree n) A i = 0 :=
  ERK.Φ_tallTree_eq_zero (fun {_ _} hij => ha _ _ hij) n i hi

/-- The explicit order barrier, directly over the reviewed order conditions. -/
theorem explicit_order_le_stages [Nontrivial R] {p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : ∀ i j : Fin s, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) : p ≤ s :=
  ERK.order_le_stages (fun {_ _} hij => ha _ _ hij) ho

end RKResearch.Certified
