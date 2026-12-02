module

public import ERKLastTwoPairImage
public import ERKUnaryDefectRepair

@[expose] public section

/-! # An exact two-pair fold has just a unary deficit at the next size -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K} {b : Fin (n+2) → K}

/-- The leading tableau's one-grade defect is purely unary, with the
literal advance of the original penultimate contrast on its child.
The two copied contrasts may use the same earlier representative. -/
theorem terminalPairFold_has_only_unary_defect
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder p A b) (enough : 4 ≤ p)
    (x z : Fin n)
    (shape : annih (treeSpace A (p-3)) =
      K ∙ terminalPairContrast (pairLast n) x ⊔ K ∙ terminalPairContrast (pairPenult n) z)
    (live : firstSeed A b (pairLast n)≠0) :
    let B := pairPrefix A
    let w := terminalPairFold x z b
    let η := terminalPairAdvance A x z (pairPenult n) z
    let r := firstSeed A b
    let κ := b (pairPenult n)-b (pairLast n)*(r (pairPenult n)/r (pairLast n))
    HasOnlyUnaryDefect (p-1) B w η κ := by
  let B := pairPrefix A
  let w := terminalPairFold x z b
  let η := terminalPairAdvance A x z (pairPenult n) z
  let r := firstSeed A b
  let κ := b (pairPenult n)-b (pairLast n)*(r (pairPenult n)/r (pairLast n))
  have penultRead (u : FiniteRootedTree) :
      (A*ᵥΦ u A) (pairPenult n)-(A*ᵥΦ u A) (pairIn z)=row η (Φ u B) := by
    let v := Φ u A
    have outside (i : Fin (n+2)) (ge : n ≤ i.val) :
        (A (pairPenult n) i-A (pairIn z) i)*v i=0 := by
      have iP : pairPenult n ≤ i := ge
      have iz : pairIn z ≤ i := by change z.val ≤ i.val; have :=z.isLt; omega
      rw [strict _ _ iP,strict _ _ iz,sub_self,zero_mul]
    calc
      _ = ∑ i : Fin (n+2),(A (pairPenult n) i-A (pairIn z) i)*v i := by
        simp only [v,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
      _ = row η (Φ u B) := by
        change _ = row (terminalPairAdvance A x z (pairPenult n) z)
          (Φ u (pairPrefix A))
        rw [terminalPairAdvance_penult strict,Φ_prefix strict]
        exact (sum_prefix_zero_tail (pairPrefixBound n) _ outside).symm
  have paid (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ p-2) :
      Φ t A (pairPenult n)=Φ t A (pairIn z) :=
    ((terminalPairShape_iff shape _).mp (Φ_mem_treeSpace A t (by omega))).2
  change HasOnlyUnaryDefect (p-1) B w η κ
  intro t ht
  have error := terminalPairFold_paid_next_error ho (by omega) x z shape live
    (Φ_mem_treeSpace A t (by omega))
  change row b (Φ t A)-row w (prefixRestrict (pairPrefixBound n) (Φ t A)) =
    κ*(Φ t A (pairPenult n)-Φ t A (pairIn z)) at error
  have difference : Φ t A (pairPenult n)-Φ t A (pairIn z)=unaryDefectRead B η t := by
    cases t with
    | leaf => simp only [Φ,Pi.one_apply,sub_self,unaryDefectRead]
    | butcherProduct left right =>
      have total : (left.order : ℕ)+(right.order : ℕ)=p-1 := by
        simpa only [FiniteRootedTree.order,PNat.add_coe] using ht
      have rp := right.order.pos
      cases left with
      | leaf => simpa only [Φ,one_mul,unaryDefectRead] using penultRead right
      | butcherProduct a d =>
        have q : (a.order : ℕ)+(d.order : ℕ)+(right.order : ℕ)=p-1 := by
          simpa only [FiniteRootedTree.order,PNat.add_coe] using total
        have ap := a.order.pos
        have dp := d.order.pos
        have l := paid (a ◂ d) (by
          simp only [FiniteRootedTree.order,PNat.add_coe]
          omega)
        have r := paid (.leaf ◂ right) (by
          simp only [FiniteRootedTree.order,PNat.add_coe,PNat.one_coe]
          omega)
        rw [Φ]
        simp only [Pi.mul_apply,l,show
            (A*ᵥΦ right A) (pairPenult n)=(A*ᵥΦ right A) (pairIn z)
              from by simpa only [Φ,one_mul] using r,
          sub_self,unaryDefectRead]
  rw [←Φ_prefix strict,difference] at error
  have orig := ho t (by omega)
  change (t.factorial : K)*row b (Φ t A)=1 at orig
  change (t.factorial : K)*(row w (Φ t B)+κ*unaryDefectRead B η t)=1
  have out : row b (Φ t A)=row w (Φ t B)+κ*unaryDefectRead B η t := by
    linear_combination error
  exact out ▸ orig

#print axioms terminalPairFold_has_only_unary_defect

end
end RKResearch.Certified.Graded.Reverse
