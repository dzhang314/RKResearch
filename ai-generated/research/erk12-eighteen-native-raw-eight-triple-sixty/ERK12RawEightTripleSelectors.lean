module
public import ERK12RawEightTripleArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

private theorem fin5_num (a : Fin 5) :
    a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 := by omega

theorem omit_one_guard (a : Fin 5) (i : Fin 4) :
    omitOne a.val i.val<5 ∧ omitOne a.val i.val≠a.val := by
  have ii : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases fin5_num a with ea|ea|ea|ea|ea <;> rcases ii with ei|ei|ei|ei <;>
    rw [ea,ei] <;> decide

theorem omit_two_guard (a b : Fin 5) (ab : a≠b) (i : Fin 3) :
    omitTwo a.val b.val i.val<5 ∧ omitTwo a.val b.val i.val≠a.val ∧
      omitTwo a.val b.val i.val≠b.val := by
  have db : a.val≠b.val := fun e=>ab (Fin.ext e)
  have ii : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases fin5_num a with ea|ea|ea|ea|ea <;> rcases fin5_num b with eb|eb|eb|eb|eb <;>
    rcases ii with ei|ei|ei <;> rw [ea,eb,ei] <;> (first | decide | omega)

#print axioms omit_one_guard
#print axioms omit_two_guard

end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
