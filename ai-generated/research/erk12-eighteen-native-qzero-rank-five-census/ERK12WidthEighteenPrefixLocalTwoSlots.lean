module
public import ERK12WidthEighteenPrefixTwoReads
public import ERKNativeTwoReadCapacity

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial ERK11BudgetFive RKCert.Endpoint RKCert.OneEscape
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def sharpOriginalClockSlice (A : Matrix (Fin 18) (Fin 18) K) (cut : Fin 18) (a : K) :
    Finset (Fin 18) :=
  (Finset.Iio cut).filter (fun i=>nodes A i=a)

theorem mem_sharpOriginalClockSlice {cut i : Fin 18} {a : K} :
    i∈sharpOriginalClockSlice A cut a ↔ i < cut ∧ nodes A i=a := by
  simp [sharpOriginalClockSlice]

/-- If the real-first original invariant core is trivial, each
local early clock has at most two original slots. The exact
local surjection is independent at each numeric clock. -/
theorem actual_all_raw_core_zero_prefix_two_slots
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (core : sharpRawAnchoredBalanced A b=⊥) (a : K) :
    (sharpOriginalClockSlice A cut a).card≤2 := by
  let S := sharpOriginalClockSlice A cut a
  by_cases empty : S=∅
  · change S.card≤2
    rw [empty]
    decide
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have atA := (mem_sharpOriginalClockSlice.mp hi).2
  let x : ClockSite (nodes A) := ⟨a,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,atA⟩⟩
  let L := sharpPrefixFibreRead A cut x
  let J : S → ClockFiber (nodes A) x := fun j=>
    ⟨j.val,Subtype.ext (mem_sharpOriginalClockSlice.mp j.property).2⟩
  let D : (ClockFiber (nodes A) x→K) →ₗ[K] (S→K) :=
    LinearMap.funLeft K K J
  have e : D.comp L=restrictStageColumns S := by
    apply LinearMap.ext
    intro v
    funext j
    change sharpPrefixFibreRead A cut x v (J j)=v j.val
    rw [sharpPrefixFibreRead_apply]
    exact ite_eq_left (mem_sharpOriginalClockSlice.mp j.property).1
  have whole : ((treeSpace A 6).map L).map D=⊤ := by
    rw [←Submodule.map_comp,e]
    apply actual_sharp_fibre_E6_restriction_full strict ho f6 S (a:=1-a)
    intro j hj
    change (1:K)-nodes A j=1-a
    rw [(mem_sharpOriginalClockSlice.mp hj).2]
  have cap : finrank K ((treeSpace A 6).map L)≤2 := by
    have bound := two_vector_capacity
      (actual_all_raw_prefix_local_two_read_span strict ho f6 allRaw cut late line head x)
    rw [core,Submodule.map_bot,finrank_bot,Nat.sub_zero] at bound
    exact bound
  have rank := Submodule.finrank_map_le D ((treeSpace A 6).map L)
  rw [whole,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at rank
  exact rank.trans cap

#print axioms actual_all_raw_core_zero_prefix_two_slots

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
