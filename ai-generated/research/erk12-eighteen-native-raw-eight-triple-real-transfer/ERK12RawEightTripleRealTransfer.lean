module
public import ERK12RawEightTripleChecks
public import ERK12QZeroFineRealBoxes

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare
open scoped Classical
noncomputable section

variable {A B : Type} {o : Ops A} {r : Ops B} {R : A → B → Prop}

private theorem cardinal_agree (h : OpsAgreement o r R)
    {g x : A} {g' x' : B} (gg : R g g') (xx : R x x') :
    R (cPrim o g x) (cPrim r g' x') := by
  have s := h.mul (h.int 132) gg
  have q3 := h.sub_agree s (h.int 330)
  have q2 := h.add (h.mul s q3) (h.int 39600)
  have q1 := h.sub_agree (h.mul s q2) (h.int 2090880)
  have q0 := h.add (h.mul s q1) (h.int 45999360)
  dsimp only [cPrim,sum,List.foldr_cons,List.foldr_nil]
  exact h.add (h.mul q0 (h.j420_agree xx 1))
    (h.add (h.mul (h.mul (h.int 132) q1) (h.j420_agree xx 2))
      (h.add (h.mul (h.mul (h.int 17424) q2) (h.j420_agree xx 3))
        (h.add (h.mul (h.mul (h.int 2299968) q3) (h.j420_agree xx 4))
          (h.add (h.mul (h.int 303595776) (h.j420_agree xx 5)) (h.int 0)))))

private theorem triple_cross_agree (h : OpsAgreement o r R)
    {Z : Nat→A} {z : Nat→B} (agree : ∀ n,R (Z n) (z n)) (a b d : Nat) :
    R (rowCross o Z a b d) (rowCross r z a b d) :=
  h.sub_agree (h.mul (cardinal_agree h (agree d) (agree b)) (h.jXD_agree (agree a)))
    (h.mul (cardinal_agree h (agree d) (agree a)) (h.jXD_agree (agree b)))

private theorem triple_term_agree (h : OpsAgreement o r R)
    {Z : Nat→A} {z : Nat→B} (agree : ∀ n,R (Z n) (z n)) (a b d e f n : Nat) :
    R (crossTerm o Z a b d e f n) (crossTerm r z a b d e f n) :=
  h.mul (h.mul (h.sub_agree (agree e) (agree f)) (triple_cross_agree h agree a b d))
    (h.mul (h.mul (cardinal_agree h (agree e) (agree a)) (cardinal_agree h (agree f) (agree a)))
      (h.power_agree (agree d) n))

private theorem triple_row_agree (h : OpsAgreement o r R)
    {Z : Nat→A} {z : Nat→B} (agree : ∀ n,R (Z n) (z n)) (a b d e f n : Nat) :
    R (affineRow o Z a b d e f n) (affineRow r z a b d e f n) :=
  h.add (h.add (triple_term_agree h agree a b d e f n) (triple_term_agree h agree a b e f d n))
    (triple_term_agree h agree a b f d e n)

theorem triple_det_agree (h : OpsAgreement o r R)
    {Z : Nat→A} {z : Nat→B} (agree : ∀ n,R (Z n) (z n)) (a b c : Nat) :
    R (tripleDet o Z a b c) (tripleDet r z a b c) := by
  apply h.det3_agree
  intro i j
  unfold tripleMatrix
  split
  · exact triple_row_agree h agree _ _ _ _ _ _
  · exact triple_row_agree h agree _ _ _ _ _ _

/-- Extends the fixed real root enumeration just for the portable
natural-index arithmetic. All selected row/column labels are
independently checked to be less than five. -/
def extendFive (z : Fin 5→ℝ) (i : Nat) : ℝ :=
  if h : i<5 then z ⟨i,h⟩ else 0

theorem extendFive_at (z : Fin 5→ℝ) (i : Fin 5) :
    extendFive z i.val=z i := by simp [extendFive,i.isLt]

theorem triple_real_det_nonzero {z : Fin 5→ℝ}
    (within : ∀ i,RealHolds (fineBox i.val) (z i)) (a b c : Fin 5)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    tripleDet realOps (extendFive z) a.val b.val c.val≠0 := by
  have sa (j : Nat) : RealHolds (fineBox j) (extendFive z j) := by
    by_cases h : j<5
    · simpa only [extendFive,dif_pos h] using within ⟨j,h⟩
    · have f : fineBox j=Interval.ofInt 0 := by
        have e := Nat.sub_add_cancel (show 5≤j from Nat.le_of_not_gt h)
        rw [←e]
        rfl
      rw [f,extendFive,dif_neg h]
      simpa only [Int.cast_zero] using real_holds_int 0
  have sound := triple_det_agree interval_real_agreement sa a.val b.val c.val
  have sign := triple_pass_of_distinct a b c ab ac bc
  exact away_ne_zero sound sign

#print axioms triple_real_det_nonzero

end
end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
