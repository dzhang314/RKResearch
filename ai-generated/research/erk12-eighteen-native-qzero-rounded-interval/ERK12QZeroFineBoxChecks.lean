module
public import ERK12QZeroSquareArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

theorem bracket_0 : bracket 0 := by unfold bracket; decide
theorem bracket_1 : bracket 1 := by unfold bracket; decide
theorem bracket_2 : bracket 2 := by unfold bracket; decide
theorem bracket_3 : bracket 3 := by unfold bracket; decide
theorem bracket_4 : bracket 4 := by unfold bracket; decide

theorem all_fine_brackets (i : Fin 5) : bracket i.val := by
  have e : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases e with e|e|e|e|e
  · rw [e]; exact bracket_0
  · rw [e]; exact bracket_1
  · rw [e]; exact bracket_2
  · rw [e]; exact bracket_3
  · rw [e]; exact bracket_4

theorem fine_boxes_separated (i j : Fin 5) (ij : i < j) :
    (fineBox i.val).hi < (fineBox j.val).lo := by
  have a : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  have b : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by omega
  have lt : i.val < j.val := ij
  rcases a with a|a|a|a|a <;> rcases b with b|b|b|b|b <;>
    rw [a,b] <;> (first | decide | omega)

#print axioms all_fine_brackets
#print axioms fine_boxes_separated

end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
