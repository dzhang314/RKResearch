module
public import RKCert.ReviewedNative.Chronological.GlobalGrades

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section

/-- The total area discarded at small initial root scales is O(B³),
not O(G B³): count the grades themselves, not the groups, so the
factor G from the group width does not enter twice. -/
theorem smallGroups_weight_sum (p G q B : ℕ) (hG : 0<G) (hq : q*G≤p)
    (hBG : G≤B) :
    (∑ u∈(Finset.range q).filter (fun u=>Nat.sqrt (visiblePop p (u*G)) < B),groupWeight p G u)
       ≤8*B^3 := by
  let S := (Finset.range q).filter (fun u=>Nat.sqrt (visiblePop p (u*G)) < B)
  let S' := (Finset.range p).filter (fun j=>Nat.sqrt (visiblePop p j)<B+1)
  have hfit (u : ℕ) (hu : u∈S) : u*G+G≤p := by
    have he := Nat.mul_le_mul_right G (Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu).1))
    rw [Nat.succ_mul] at he
    exact he.trans hq
  have hs : keptGrades S G⊆S' := by
    intro j hj
    obtain ⟨u,hu,hu1,hu2⟩ := keptGrades_mem.mp hj
    have hroot := Nat.sqrt_lt.mp (Finset.mem_filter.mp hu).2
    have hp' := (visiblePop_lipschitz p (u*G) j hu1).2
    have he : (B+1)*(B+1)=B*B+2*B+1 := by ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hfit u hu; omega),?_⟩
    apply Nat.sqrt_lt.mpr
    rw [he]
    omega
  have hcard : S'.card≤2*(B+1)*(B+1) := by
    have he := smallGroups_card p 1 p (B+1) (by decide) (by omega)
    simpa only [Nat.mul_one] using he
  have hterm (j : ℕ) (hj : j∈S') : Nat.sqrt (visiblePop p j)≤B := by
    have := (Finset.mem_filter.mp hj).2
    omega
  have hB : 1≤B := by omega
  have hB' : B+1≤2*B := by omega
  change (∑ u∈S,∑ j∈Finset.range G,Nat.sqrt (visiblePop p (u*G+j)))≤_
  rw [←keptGrades_sum S G (fun j=>Nat.sqrt (visiblePop p j))]
  calc
    _≤∑ j∈S',Nat.sqrt (visiblePop p j) := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>Nat.zero_le _)
    _≤∑ _j∈S',B := Finset.sum_le_sum hterm
    _=S'.card*B := by simp
    _≤2*(B+1)*(B+1)*B := Nat.mul_le_mul_right _ hcard
    _≤2*(2*B)*(2*B)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hB') hB')
    _=_ := by ring

/-- The retained-area estimate with the small-area term charged only
once per grade. The heavy-group argument is unchanged. -/
theorem kept_groups_weight_lower_cubic (p h B G q : ℕ) (marks : ℕ→ℕ)
    (hh : 2≤h) (hG : 0<G) (hq : q*G≤p)
    (hB : h≤B) (hBig : G≤B) (hscale : 32*G*h*h*h≤B) :
    h*(∑ u∈Finset.range q,groupWeight p G u)≤
      (h+1)*(∑ u∈keptGroups p h B G q marks,groupBase p G u)+
      (∑ u∈Finset.range q,marks u)+8*h*B^3 := by
  let J := keptGroups p h B G q marks
  let small := fun u=>Nat.sqrt (visiblePop p (u*G)) < B
  have hterm (u : ℕ) (hu : u∈Finset.range q) :
      h*groupWeight p G u≤(if u∈J then (h+1)*groupBase p G u else 0)+
        marks u+(if small u then h*groupWeight p G u else 0) := by
    by_cases hkeep : u∈J
    · have hs := (Finset.mem_filter.mp hkeep).2
      have hw := (groupWeight_close p G u (hBig.trans hs.1)).1
      have h' : h*groupWeight p G u≤(h+1)*groupBase p G u := by
        calc
          _ ≤ h*(groupBase p G u+G) := Nat.mul_le_mul_left h hw
          _ = h*groupBase p G u+h*G := by ring
          _ ≤ h*groupBase p G u+groupBase p G u := Nat.add_le_add_left (by
            unfold groupBase
            rw [Nat.mul_comm h G]
            exact Nat.mul_le_mul_left G (hB.trans hs.1)) _
          _ = _ := by ring
      rw [if_pos hkeep]
      exact h'.trans (by omega)
    · rw [if_neg hkeep,zero_add]
      by_cases hsmall : small u
      · rw [if_pos hsmall]
        omega
      · rw [if_neg hsmall,add_zero]
        have hs : B≤Nat.sqrt (visiblePop p (u*G)) := le_of_not_gt hsmall
        have hheavy : visiblePop p (u*G)<16*h*h*marks u := by
          by_contra hn
          exact hkeep (Finset.mem_filter.mpr ⟨hu,hs,le_of_not_gt hn⟩)
        exact groupWeight_heavy p h B G u (marks u) (by omega) hBig hscale hs hheavy
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,← Finset.mul_sum,← Finset.mul_sum]
  have hJ : (Finset.range q).filter (fun u=>u∈J)=J := by
    ext u
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun hu=>(Finset.mem_filter.mp hu).1
  rw [hJ]
  have hs := Nat.mul_le_mul_left h (smallGroups_weight_sum p G q B hG hq hBig)
  change (h+1)*(∑ u∈J,groupBase p G u)+(∑ u∈Finset.range q,marks u)+
    h*(∑ u∈(Finset.range q).filter small,groupWeight p G u)≤_
  change h*(∑ u∈(Finset.range q).filter small,groupWeight p G u)≤h*(8*B^3) at hs
  change _≤(h+1)*(∑ u∈J,groupBase p G u)+(∑ u∈Finset.range q,marks u)+8*h*B^3
  rw [show 8*h*B^3=h*(8*B^3) by ring]
  omega

variable {K : Type*} [Field K] {n : ℕ}

/-- Large-order area accounting with a cubic, rather than
group-width times cubic, small-grade loss. -/
theorem actual_kept_group_area_cubic (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (p h B G : ℕ) (hh : 2≤h) (hG : 0<G) (hp : 0<p)
    (hB : h≤B) (hBig : G≤B) (hscale : 32*G*h*h*h≤B) :
    let q := (p-1)/G
    let marks := fun u=>windowMarks D V (u*G) (u*G+G)
    h*visibleRootSum p≤
      (h+1)*(∑ u∈keptGroups p h B G q marks,groupBase p G u)+
      2*n+8*h*B^3+h*G*Nat.sqrt p := by
  let q := (p-1)/G
  let marks := fun u=>windowMarks D V (u*G) (u*G+G)
  have hq : q*G≤p := by
    have he := Nat.mul_div_le (p-1) G
    rw [Nat.mul_comm] at he
    exact he.trans (Nat.sub_le _ _)
  have he := kept_groups_weight_lower_cubic p h B G q marks hh hG hq hB hBig hscale
  have ht := Nat.mul_le_mul_left h (groupWeight_tail p G hG hp)
  rw [Nat.mul_add] at ht
  have hm := gradeGroups_marks_sum D V hD hV G q
  have hm' := windowMarks_le_twice_stages D V 0 (q*G)
  change (∑ u∈Finset.range q,marks u)=windowMarks D V 0 (q*G) at hm
  change h*visibleRootSum p≤(h+1)*(∑ u∈keptGroups p h B G q marks,groupBase p G u)+2*n+8*h*B^3+h*G*Nat.sqrt p
  change h*(∑ u∈Finset.range q,groupWeight p G u)≤(h+1)*(∑ u∈keptGroups p h B G q marks,groupBase p G u)+(∑ u∈Finset.range q,marks u)+8*h*B^3 at he
  rw [←Nat.mul_assoc] at ht
  change h*visibleRootSum p≤h*(∑ u∈Finset.range q,groupWeight p G u)+h*G*Nat.sqrt p at ht
  omega

end
end RKResearch.Certified.Graded.Chronological
