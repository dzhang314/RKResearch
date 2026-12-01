module
public import ERK12WidthEighteenPrefixLocalTwoSlots

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial Module ERK11BudgetFive RKCert.Endpoint
open RKCert.Endpoint.WeightedClock RKCert.OneEscape
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem sharp_spread_fibre_coeff_read (cut : Fin 18) (x : ClockSite (nodes A))
    (a : Fin 7 → K) :
    sharpPrefixFibreRead A cut x (coeffEval A 6 a) =
      (∑ j : Fin 7,a j*(x:K)^j.val) • sharpPrefixFibreRead A cut x 1 := by
  ext i
  by_cases early : i.val < cut
  · have label : nodes A i.val=(x:K) := congrArg Subtype.val i.property
    simp only [sharpPrefixFibreRead_apply,Pi.smul_apply,smul_eq_mul,
      ite_eq_left early,Pi.one_apply,mul_one,coeffEval_apply,
      Finset.sum_apply,Fin.val_cast,Pi.smul_apply,normTree_clockTree,label]
  · simp [sharpPrefixFibreRead_apply,early]

private theorem sharp_spread_fibre_weighted_read (cut : Fin 18) (x : ClockSite (nodes A))
    (w : Fin 18 → K) (P : K[X]) :
    sharpPrefixFibreRead A cut x (weightedEval (nodes A) w P)=
      P.eval (x:K) • sharpPrefixFibreRead A cut x w := by
  ext i
  have label : nodes A i.val=(x:K) := congrArg Subtype.val i.property
  by_cases early : i.val < cut <;>
    simp [sharpPrefixFibreRead_apply,early,weightedEval_apply,label]

variable [CharZero K]

/-- The actual original prefix E6 has just two read features over
the true restricted core at each old numeric clock. The old spill
is removed only by its actual late zero, not by changing tableau. -/
theorem actual_spread_prefix_local_two_read_span
    (ho : HasOrder 12 A b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (x : ClockSite (nodes A)) :
    let R := sharpPrefixFibreRead A cut x
    let G := (sharpRawAnchoredBalanced A b).map R
    (treeSpace A 6).map R≤(G ⊔ K ∙ R 1) ⊔ K ∙ R w := by
  dsimp only
  let R := sharpPrefixFibreRead A cut x
  let G := (sharpRawAnchoredBalanced A b).map R
  rintro _ ⟨v,grade,rfl⟩
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at grade
  obtain ⟨_,⟨coeff,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp grade
  rw [line,head,
    chain_eq_core_sup_moving,←weightedBand_eq_actual_clock_chain] at hz
  obtain ⟨u,hu,_,hd,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hd
  obtain ⟨g,hg,_,hp,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hp
  change R (coeffEval A 6 coeff+(g+weightedEval (nodes A) w P+d • η))∈(G ⊔ K∙R 1) ⊔ K∙R w
  rw [map_add,map_add,map_add,map_smul,sharp_fibre_late_read_zero cut x late,smul_zero,add_zero,
    sharp_spread_fibre_coeff_read,sharp_spread_fibre_weighted_read]
  have a : (∑ j : Fin 7, coeff j*(x:K)^j.val) • R 1∈(G ⊔ K∙R 1) ⊔ K∙R w :=
    (show K∙R 1≤(G ⊔ K∙R 1) ⊔ K∙R w from le_sup_right.trans le_sup_left)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have bG : R g∈(G ⊔ K∙R 1) ⊔ K∙R w :=
    (show G≤(G ⊔ K∙R 1) ⊔ K∙R w from le_sup_left.trans le_sup_left)
      (Submodule.mem_map_of_mem hg)
  have wB : P.eval (x:K) • R w∈(G ⊔ K∙R 1) ⊔ K∙R w :=
    (show K∙R w≤(G ⊔ K∙R 1) ⊔ K∙R w from le_sup_right)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact Submodule.add_mem _ a (Submodule.add_mem _ bG wB)

/-- In the exact late-line frame any subset of living original
prefix rows occupying one numeric clock has at most two slots.
The original core vanishes there because these rows are living;
no assumption that the core itself is zero or all quintics raw. -/
theorem actual_spread_prefix_living_fibre_two_slots
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (cut : Fin 18) {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (S : Finset (Fin 18)) {a : K}
    (early : ∀ i∈S,i < cut) (living : ∀ i∈S,b i≠0) (label : ∀ i∈S,nodes A i=a) :
    S.card≤2 := by
  by_cases empty : S=∅
  · rw [empty]
    decide
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let x : ClockSite (nodes A) := ⟨a,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,label i hi⟩⟩
  let L := sharpPrefixFibreRead A cut x
  let J : S → ClockFiber (nodes A) x := fun j=>⟨j.val,Subtype.ext (label j.val j.property)⟩
  let D : (ClockFiber (nodes A) x→K) →ₗ[K] (S→K) := LinearMap.funLeft K K J
  have e : D.comp L=restrictStageColumns S := by
    apply LinearMap.ext
    intro v
    funext j
    change sharpPrefixFibreRead A cut x v (J j)=v j.val
    rw [sharpPrefixFibreRead_apply]
    exact ite_eq_left (early j.val j.property)
  have full := actual_sharp_fibre_E6_restriction_full strict ho f6 S (a:=1-a) (by
    intro j hj
    change (1:K)-nodes A j=1-a
    rw [label j hj])
  let G := sharpRawAnchoredBalanced A b
  have raw0 : G.map (restrictStageColumns S)=⊥ := by
    apply bot_unique
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot]
    funext j
    change v j.val=0
    have raw := (mem_sharpRawAnchoredBalanced.mp hv).1.1
    exact (mul_eq_zero.mp (mem_ghostSpace.mp raw j.val)).resolve_left (living j.val j.property)
  have span := actual_spread_prefix_local_two_read_span ho cut late line head x
  change (treeSpace A 6).map L ≤ (G.map L ⊔ K ∙ L 1) ⊔ K ∙ L w at span
  have copied := Submodule.map_mono (f:=D) span
  simp only [Submodule.map_sup,Submodule.map_span,Set.image_singleton,
    ←Submodule.map_comp,e,raw0,full] at copied
  have cap := two_vector_capacity copied
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,
    finrank_bot,Nat.sub_zero] at cap
  exact cap

#print axioms actual_spread_prefix_local_two_read_span
#print axioms actual_spread_prefix_living_fibre_two_slots

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
