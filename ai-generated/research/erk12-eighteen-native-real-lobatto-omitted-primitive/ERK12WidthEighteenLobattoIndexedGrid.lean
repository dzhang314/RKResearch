module
public import ERK12WidthEighteenLobattoRealRootBoxes

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals

open GaussIntervals CardinalPair
noncomputable section

/-- A finite real clock grid tied to the precise portable integer
box IDs. Arbitrary actual tableau labels are matched only by
proved polynomial root exhaustiveness. -/
structure IndexedRealLobattoGrid (z : Nat→ℝ) : Prop where
  bounded : ∀ i≤6,Holds (lobattoBox i) (z i)
  injective : Set.InjOn z {i | i≤6}
  reverseLabel : ∀ x : ℝ,x=1∨originalLobattoClockD x=0 → ∃ j∈reverseIds,z j=x
  forwardLabel : ∀ x : ℝ,x=0∨originalLobattoClockD x=0 → ∃ j∈forwardIds,z j=x

def indexedLobattoValue (u : Fin 5→ℝ) (j : Nat) : ℝ :=
  if h : 1≤j ∧ j≤5 then u ⟨j-1,by omega⟩ else if j=6 then 1 else 0

theorem indexed_lobatto_origin (u : Fin 5→ℝ) : indexedLobattoValue u 0=0 := by
  simp [indexedLobattoValue]

theorem indexed_lobatto_terminal (u : Fin 5→ℝ) : indexedLobattoValue u 6=1 := by
  simp [indexedLobattoValue]

theorem indexed_lobatto_interior (u : Fin 5→ℝ) (i : Fin 5) :
    indexedLobattoValue u (i.val+1)=u i := by
  have band : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 5 := by omega
  unfold indexedLobattoValue
  rw [dite_eq_left band]
  congr 1 <;> apply Fin.ext <;> simp

theorem reverseIds_mem {j : Nat} : j∈reverseIds ↔ 1≤j ∧ j≤6 := by
  simp only [reverseIds,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem forwardIds_mem {j : Nat} : j∈forwardIds ↔ j≤5 := by
  simp only [forwardIds,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem exists_indexed_real_lobatto_grid :
    ∃ z : Nat→ℝ,IndexedRealLobattoGrid z := by
  obtain ⟨u,ordered,inside,exhaustive⟩ := real_lobatto_five_exact_boxes
  have mid (j : Nat) (h : 1≤j ∧ j≤5) :
      ∃ i : Fin 5,i.val+1=j ∧ indexedLobattoValue u j=u i := by
    let i : Fin 5 := ⟨j-1,by omega⟩
    have eq : i.val+1=j := by
      change j-1+1=j
      omega
    exact ⟨i,eq,eq ▸ indexed_lobatto_interior u i⟩
  have bounds (i : Fin 5) : 0<u i ∧ u i<1 :=
    lobatto_interior_bounds i (inside i).1 (inside i).2
  have monotone (i j : Nat) (j6 : j≤6) (lt : i<j) :
      indexedLobattoValue u i < indexedLobattoValue u j := by
    by_cases i0 : i=0
    · subst i
      rw [indexed_lobatto_origin]
      by_cases j1 : j=6
      · subst j
        rw [indexed_lobatto_terminal]
        exact zero_lt_one
      · obtain ⟨l,_,e⟩ := mid j (by omega)
        rw [e]
        exact (bounds l).1
    · obtain ⟨k,eqk,e⟩ := mid i (by omega)
      rw [e]
      by_cases j1 : j=6
      · subst j
        rw [indexed_lobatto_terminal]
        exact (bounds k).2
      · obtain ⟨l,eql,e'⟩ := mid j (by omega)
        rw [e']
        exact ordered (show k<l from by change k.val<l.val; omega)
  refine ⟨indexedLobattoValue u,⟨?_,?_,?_,?_⟩⟩
  · intro j j6
    by_cases j0 : j=0
    · subst j
      rw [indexed_lobatto_origin]
      simpa only [lobattoBox,Int.cast_zero] using point_holds 0
    · by_cases j1 : j=6
      · subst j
        rw [indexed_lobatto_terminal]
        simpa only [lobattoBox,Int.cast_one] using point_holds 1
      · obtain ⟨i,eq,e⟩ := mid j (by omega)
        rw [←eq,indexed_lobatto_interior]
        exact lobatto_interior_holds i (inside i).1 (inside i).2
  · intro i i6 j j6 ee
    rcases lt_trichotomy i j with lt|he|lt
    · exact ((ne_of_lt (monotone i j j6 lt)) ee).elim
    · exact he
    · exact ((ne_of_lt (monotone j i i6 lt)) ee.symm).elim
  · intro x hx
    rcases hx with rfl|root
    · exact ⟨6,reverseIds_mem.mpr (by decide),indexed_lobatto_terminal u⟩
    · obtain ⟨i,eq⟩ := (exhaustive x).mp root
      exact ⟨i.val+1,reverseIds_mem.mpr (by omega),(indexed_lobatto_interior u i).trans eq⟩
  · intro x hx
    rcases hx with rfl|root
    · exact ⟨0,forwardIds_mem.mpr (by decide),indexed_lobatto_origin u⟩
    · obtain ⟨i,eq⟩ := (exhaustive x).mp root
      exact ⟨i.val+1,forwardIds_mem.mpr (by omega),(indexed_lobatto_interior u i).trans eq⟩

#print axioms exists_indexed_real_lobatto_grid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals
end
