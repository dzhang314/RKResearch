module
public import SDIRKSevenWidthEightDegree30Boundary
public import SDIRKSevenSingularCacheChecked

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour

/-- The actual exact-width obstruction, with every finite arithmetic receipt
filled. The independent standard-axiom theorem retains explicit replays. -/
theorem no_actual_width_eight_order_seven {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : False :=
  no_actual_width_eight_order_seven_of_degree30_units
    singularUnitZChecked singularUnitAChecked ho ha hd hγ

#print axioms no_actual_width_eight_order_seven

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
