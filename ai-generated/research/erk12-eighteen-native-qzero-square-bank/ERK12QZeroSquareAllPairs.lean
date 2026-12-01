module
public import ERK12QZeroSquareMemoPair01
public import ERK12QZeroSquareMemoPair02
public import ERK12QZeroSquareMemoPair03
public import ERK12QZeroSquareMemoPair04
public import ERK12QZeroSquareMemoPair10
public import ERK12QZeroSquareMemoPair12
public import ERK12QZeroSquareMemoPair13
public import ERK12QZeroSquareMemoPair14
public import ERK12QZeroSquareMemoPair20
public import ERK12QZeroSquareMemoPair21
public import ERK12QZeroSquareMemoPair23
public import ERK12QZeroSquareMemoPair24
public import ERK12QZeroSquareMemoPair30
public import ERK12QZeroSquareMemoPair31
public import ERK12QZeroSquareMemoPair32
public import ERK12QZeroSquareMemoPair34
public import ERK12QZeroSquareMemoPair40
public import ERK12QZeroSquareMemoPair41
public import ERK12QZeroSquareMemoPair42
public import ERK12QZeroSquareMemoPair43

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

theorem all_square_box_pairs (early : Bool) (a b : Fin 5) (different : a≠b) :
    checkPair early a.val b.val=true := by
  have ne : a.val≠b.val := fun same=>different (Fin.ext same)
  have ai : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 := by omega
  have bi : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=4 := by omega
  rcases ai with a0|a1|a2|a3|a4
  · rcases bi with b0|b1|b2|b3|b4
    · exact (ne (a0.trans b0.symm)).elim
    · simpa only [a0,b1] using memo_pair_0_1 early
    · simpa only [a0,b2] using memo_pair_0_2 early
    · simpa only [a0,b3] using memo_pair_0_3 early
    · simpa only [a0,b4] using memo_pair_0_4 early
  · rcases bi with b0|b1|b2|b3|b4
    · simpa only [a1,b0] using memo_pair_1_0 early
    · exact (ne (a1.trans b1.symm)).elim
    · simpa only [a1,b2] using memo_pair_1_2 early
    · simpa only [a1,b3] using memo_pair_1_3 early
    · simpa only [a1,b4] using memo_pair_1_4 early
  · rcases bi with b0|b1|b2|b3|b4
    · simpa only [a2,b0] using memo_pair_2_0 early
    · simpa only [a2,b1] using memo_pair_2_1 early
    · exact (ne (a2.trans b2.symm)).elim
    · simpa only [a2,b3] using memo_pair_2_3 early
    · simpa only [a2,b4] using memo_pair_2_4 early
  · rcases bi with b0|b1|b2|b3|b4
    · simpa only [a3,b0] using memo_pair_3_0 early
    · simpa only [a3,b1] using memo_pair_3_1 early
    · simpa only [a3,b2] using memo_pair_3_2 early
    · exact (ne (a3.trans b3.symm)).elim
    · simpa only [a3,b4] using memo_pair_3_4 early
  · rcases bi with b0|b1|b2|b3|b4
    · simpa only [a4,b0] using memo_pair_4_0 early
    · simpa only [a4,b1] using memo_pair_4_1 early
    · simpa only [a4,b2] using memo_pair_4_2 early
    · simpa only [a4,b3] using memo_pair_4_3 early
    · exact (ne (a4.trans b4.symm)).elim

#print axioms all_square_box_pairs

end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
