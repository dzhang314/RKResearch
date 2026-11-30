module
public import ERK12NativeCardinalPrimitive

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial
variable {K : Type*} [Field K]

theorem cardinal_input_degree (g : K) : (cardinalInput g).natDegree≤5 := by
  dsimp only [cardinalInput]
  repeat' apply natDegree_add_le_of_degree_le
  all_goals
    apply (natDegree_monomial_le _).trans
    decide

#print axioms cardinal_input_degree

end RKResearch.Certified.Graded.ERK12.CardinalPair
end
