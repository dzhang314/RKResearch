module
public import ERK12RawEightTripleCached0
public import ERK12RawEightTripleCached1
public import ERK12RawEightTripleCached2
public import ERK12RawEightTripleCached3
public import ERK12RawEightTripleCached4

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

theorem triple_pass_of_distinct (a b c : Fin 5)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    triplePass a.val b.val c.val = true := by
  have ab0 : a.val≠b.val := fun e=>ab (Fin.ext e)
  have ac0 : a.val≠c.val := fun e=>ac (Fin.ext e)
  have bc0 : b.val≠c.val := fun e=>bc (Fin.ext e)
  have ea : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 := by omega
  rcases ea with e|e|e|e|e
  · rw [e]
    exact triple_first_0 _ _ b.isLt c.isLt (e ▸ ab0) (e ▸ ac0) bc0
  · rw [e]
    exact triple_first_1 _ _ b.isLt c.isLt (e ▸ ab0) (e ▸ ac0) bc0
  · rw [e]
    exact triple_first_2 _ _ b.isLt c.isLt (e ▸ ab0) (e ▸ ac0) bc0
  · rw [e]
    exact triple_first_3 _ _ b.isLt c.isLt (e ▸ ab0) (e ▸ ac0) bc0
  · rw [e]
    exact triple_first_4 _ _ b.isLt c.isLt (e ▸ ab0) (e ▸ ac0) bc0

#print axioms triple_pass_of_distinct

end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
