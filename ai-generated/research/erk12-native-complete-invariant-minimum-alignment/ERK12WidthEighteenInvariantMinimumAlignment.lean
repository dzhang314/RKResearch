module

public import ERK12AffineNormalizedTail
public import ERK12WidthEighteenAffineExceptionalExit

@[expose] public section

/-! # Every clock-invariant minimum-sextic width-eighteen case aligns -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The complete clock-invariant minimum-sextic reduction over a
characteristic-zero field. Rank four and non-eigen residuals use
the existing coordinate algebra exits; rank three with an eigenrow
uses actual quartic fibres and the true chronological affine graph.
This asserts same-width alignment, not exclusion of the aligned case. -/
theorem actual_minimum_invariant_width_eighteen_aligns
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    AlignedOrdinaryTwelveWidthEighteen K := by
  classical
  by_contra no
  rcases actual_minimum_invariant_aligns_or_rank_three_eigen floor strict ho f6 stable with
    already|⟨f4,nonaligned,x,eigen⟩
  · exact no already
  rcases actual_invariant_rank_three_aligns_or_affine_support floor strict ho f4 f6 nonaligned stable eigen with
    already|⟨w,hw,aff,support⟩
  · exact no already
  obtain ⟨z,ph,pz,shape⟩ := actual_affine_deficits_late_placement floor strict ho f6 no nonaligned stable w aff support
  let t := Fin.last 17
  have sizes : (QuarticLabel A t=z → Fintype.card (QuarticSites A z)=4) ∧
      (QuarticLabel A t≠z → Fintype.card (QuarticSites A z)=3) := by
    rcases shape with ⟨n,ht,_⟩|⟨n,y,yz,ht,_,_,_⟩
    · exact ⟨fun _=>n,fun ne=>(ne ht).elim⟩
    · exact ⟨fun eq=>(yz (ht.symm.trans eq)).elim,fun _=>n⟩
  obtain ⟨a,d,ad,az,dz,θ,τ,θ0,θ1,reads⟩ :=
    actual_invariant_affine_normalized_tail floor strict ho f6 no nonaligned stable eigen hw z (aff z) ph pz sizes
  have matched : ProfileEq (treeSpace A 4) (pairIn a) (pairIn d) :=
    profileSiteOf_eq_iff.mp (az.trans dz.symm)
  have anchors (u : FiniteRootedTree) (hu : (u.order : ℕ)≤5) :
      Φ u A (pairIn a)=Φ u A (pairIn d) := matched _ (Φ_mem_treeSpace A u hu)
  have dispatch (choice : Fin 16⊕K)
      (ht : ∀ v∈treeSpace A 9, v t=row (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)) : False := by
    apply no (actual_width_eighteen_affine_chart_aligns floor strict ho f6 ad θ θ0 θ1 choice anchors eigen ?_)
    intro v hv
    apply linearTailCopy_restrict
    · rw [affineReadbackRow_at]
      exact (reads v hv).1
    · exact ht v hv
  rcases shape with ⟨_,tz,_⟩|⟨_,y,_,ty,_,_,r,echo⟩
  · apply dispatch (Sum.inr τ)
    intro v hv
    change v t=row (affineReadbackRow a d τ) (prefixRestrict (pairPrefixBound 16) v)
    rw [affineReadbackRow_at]
    exact (reads v hv).2 tz
  · apply dispatch (Sum.inl r)
    intro v hv
    change v t=row (coordinate r) (prefixRestrict (pairPrefixBound 16) v)
    rw [row_apply,dotProduct_comm,←row_apply,row_coordinate]
    exact echo v hv

#print axioms actual_minimum_invariant_width_eighteen_aligns

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
