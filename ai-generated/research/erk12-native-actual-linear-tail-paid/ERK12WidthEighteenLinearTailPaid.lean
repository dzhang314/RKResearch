module

public import ERKLinearTailFold
public import ERK12WidthEighteenNinthPrefixFree

@[expose] public section

/-! # True order-ten affine graph fold and nonzero next-order residual -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The output coefficient of the unique paid penultimate discrepancy. -/
abbrev linearTailDiscrepancyCoefficient
    (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18 → K) : K :=
  b (pairPenult 16)-b (pairLast 16)*
    (firstSeed A b (pairPenult 16)/firstSeed A b (pairLast 16))

/-- Native actual graph fold. Its ordinary order is ten, and the
entire order-eleven error uses the single displayed physical row.
The two folded reflected rows are exactly zero. -/
structure WidthEighteenLinearTailPaid (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (P T : Fin 16→K) : Prop where
  orderTen : HasOrder 10 (prefixMatrix A (pairPrefixBound 16)) (linearTailFold P T b)
  firstFold : linearTailFold P T (firstSeed A b)=0
  advanceFold : linearTailFold P T (mat A.transpose (firstSeed A b))=0
  nonzero : linearTailDiscrepancyCoefficient A b≠0
  nextError : ∀ v∈treeSpace A 10,
    row b v-row (linearTailFold P T b) (prefixRestrict (pairPrefixBound 16) v)=
      linearTailDiscrepancyCoefficient A b*
        (v (pairPenult 16)-row P (prefixRestrict (pairPrefixBound 16) v))

/-- Under the actual original order and true numerical prefix
isomorphism, an exact linear tail chart gives a genuine retained
width-sixteen ordinary-order-ten tableau, and its next residual is
nonzero by the known ordinary order-eleven floor. No use is made of
a weighted order floor or an assumption of nonzero folded masses. -/
theorem actual_width_eighteen_linear_tail_paid
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    (P T : Fin 16→K)
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy P T (prefixRestrict (pairPrefixBound 16) v)=v) :
    WidthEighteenLinearTailPaid A b P T := by
  let E := treeSpace A 9
  let r := firstSeed A b
  let w := linearTailFold P T b
  let F : (Fin 18 → K) →ₗ[K] (Fin 16 → K) := prefixRestrict (pairPrefixBound 16)
  obtain ⟨_,rt,_⟩ := actual_width_eighteen_nonalignable_terminal_contacts strict ho no
  obtain ⟨Q,read⟩ := actual_width_eighteen_ninth_prefix_free floor strict ho f6 no
  have span (u : Fin 16→K) : linearTailCopy P T u∈E := by
    let v := Q.symm u
    have eq : F v.val=u := by
      funext i
      change v.val (pairIn i)=u i
      exact (read v i).symm.trans (congrFun (Q.apply_symm_apply u) i)
    rw [←eq,graph _ v.property]
    exact v.property
  have desc {q : Fin 18→K} (hq : q∈annih E) : linearTailFold P T q=0 := by
    funext i
    rw [←row_coordinate (linearTailFold P T q) i,linearTailFold_read]
    simpa only [Pi.zero_apply] using mem_annih.mp hq _ (span (coordinate i))
  have paid10 : r∈annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have first : linearTailFold P T r=0 :=
    desc (annih_antitone (treeSpace_mono A (by decide : 9≤10)) paid10)
  have adv : linearTailFold P T (mat A.transpose r)=0 := by
    apply desc
    apply mem_annih.mpr
    intro v hv
    rw [row_mat_transpose]
    exact mem_annih.mp paid10 _ (mat_treeSpace A 9 hv)
  have order10 : HasOrder 10 (prefixMatrix A (pairPrefixBound 16)) w :=
    linearTailFold_hasOrder P T strict ho (by decide)
      (fun t ht=>graph _ (Φ_mem_treeSpace A t ht))
  have gap (v : Fin 18→K) (hv : v∈treeSpace A 10) :
      row b v-row w (F v)=linearTailDiscrepancyCoefficient A b*(v (pairPenult 16)-row P (F v)) :=
    linearTailFold_error_one_direction P T b r v rt (mem_annih.mp paid10 _ hv)
      (by rw [first]; simp [row_apply])
  have live : linearTailDiscrepancyCoefficient A b≠0 := by
    intro z
    have impossible : HasOrder 11 (prefixMatrix A (pairPrefixBound 16)) w := by
      intro t ht
      have e := gap (Φ t A) (Φ_mem_treeSpace A t ht)
      rw [z,zero_mul] at e
      change (t.factorial : K)*row w (Φ t (prefixMatrix A (pairPrefixBound 16)))=1
      rw [show Φ t (prefixMatrix A (pairPrefixBound 16))= F (Φ t A) from Φ_prefix strict (pairPrefixBound 16) t,←sub_eq_zero.mp e]
      exact ho t (ht.trans (by decide : 11≤12))
    exact floor _ w (prefix_strict_lower strict (pairPrefixBound 16)) impossible
  exact ⟨order10,first,adv,live,gap⟩

#print axioms actual_width_eighteen_linear_tail_paid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
