module
public import ERK12WidthEighteenPrefixFibreRanks
public import ERK12WidthEighteenPrefixPrimitiveShadow

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial Module ERK11BudgetFive RKCert.Endpoint
open RKCert.Endpoint.WeightedClock RKCert.OneEscape
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def sharpPrefixFibreRead (A : Matrix (Fin 18) (Fin 18) K) (cut : Fin 18)
    (x : ClockSite (nodes A)) : (Fin 18 → K) →ₗ[K] (ClockFiber (nodes A) x → K) :=
  (clockFiberRestrict (nodes A) x).comp (physicalPrefixMask cut)

theorem sharpPrefixFibreRead_apply (cut : Fin 18) (x : ClockSite (nodes A)) (v : Fin 18 → K)
    (i : ClockFiber (nodes A) x) :
    sharpPrefixFibreRead A cut x v i=(if i.val < cut then v i.val else 0) :=
  physicalPrefixMask_apply cut v i.val

theorem sharpPrefixFibreRead_columns (cut : Fin 18) (x : ClockSite (nodes A))
    (U : Submodule K (Fin 18 → K)) :
    U.map (sharpPrefixFibreRead A cut x)=clockFiberColumns (nodes A) (U.map (physicalPrefixMask cut)) x :=
  Submodule.map_comp _ _ _

/-- Original block matching is precisely membership of the actual
local prefix read in the corresponding original image. -/
theorem sharp_blockMatch_iff_fibre_read (cut : Fin 18) (x : ClockSite (nodes A))
    (U : Submodule K (Fin 18 → K)) (v : Fin 18 → K) :
    blockMatch (nodes A) v U (x:K) cut.val ↔
      sharpPrefixFibreRead A cut x v∈U.map (sharpPrefixFibreRead A cut x) := by
  constructor
  · rintro ⟨u,hu,agree⟩
    refine ⟨u,hu,?_⟩
    ext i
    have label : nodes A i.val=(x:K) := congrArg Subtype.val i.property
    by_cases early : i.val < cut
    · rw [sharpPrefixFibreRead_apply,sharpPrefixFibreRead_apply,
        ite_eq_left early,ite_eq_left early,agree i.val early label]
    · simp [sharpPrefixFibreRead_apply,early]
  · rintro ⟨u,hu,read⟩
    refine ⟨u,hu,fun i early same=>?_⟩
    let j : ClockFiber (nodes A) x := ⟨i,Subtype.ext same⟩
    have eq := congrFun read j
    change sharpPrefixFibreRead A cut x u j=sharpPrefixFibreRead A cut x v j at eq
    simpa only [sharpPrefixFibreRead_apply,ite_eq_left (show j.val < cut from early)] using eq

private theorem sharp_fibre_coeff_read (cut : Fin 18) (x : ClockSite (nodes A))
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

private theorem sharp_fibre_weighted_read (cut : Fin 18) (x : ClockSite (nodes A))
    (w : Fin 18 → K) (P : K[X]) :
    sharpPrefixFibreRead A cut x (weightedEval (nodes A) w P)=
      P.eval (x:K) • sharpPrefixFibreRead A cut x w := by
  ext i
  have label : nodes A i.val=(x:K) := congrArg Subtype.val i.property
  by_cases early : i.val < cut <;>
    simp [sharpPrefixFibreRead_apply,early,weightedEval_apply,label]

theorem sharp_fibre_late_read_zero (cut : Fin 18) (x : ClockSite (nodes A))
    {η : Fin 18 → K} (late : LateAt cut.val η) :
    sharpPrefixFibreRead A cut x η=0 := by
  ext i
  by_cases early : i.val < cut
  · simp [sharpPrefixFibreRead_apply,early,late i.val early]
  · simp [sharpPrefixFibreRead_apply,early]

variable [CharZero K]

/-- The actual all-raw prefix E6 has just two read features over
the true restricted core at each old numeric clock. The old spill
is removed only by its actual late zero, not by changing tableau. -/
theorem actual_all_raw_prefix_local_two_read_span
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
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
  rw [line,actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw,head,
    chain_eq_core_sup_moving,←weightedBand_eq_actual_clock_chain] at hz
  obtain ⟨u,hu,_,hd,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hd
  obtain ⟨g,hg,_,hp,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hp
  change R (coeffEval A 6 coeff+(g+weightedEval (nodes A) w P+d • η))∈(G ⊔ K∙R 1) ⊔ K∙R w
  rw [map_add,map_add,map_add,map_smul,sharp_fibre_late_read_zero cut x late,smul_zero,add_zero,
    sharp_fibre_coeff_read,sharp_fibre_weighted_read]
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

/-- Bind a paid actual original-prefix shadow to a fixed physical
fibre, with no division or hidden clock-rank assumptions. -/
theorem sharp_paid_shadow_fibre_relation (cut : Fin 18) (x : ClockSite (nodes A))
    {f P : K[X]} {v w : Fin 18 → K}
    (pointwise : ∀ i : Fin 18,i < cut → (primitive f).eval (nodes A i)=
      v i+P.eval (nodes A i)*w i) :
    (primitive f).eval (x:K) • sharpPrefixFibreRead A cut x 1=
      sharpPrefixFibreRead A cut x v+P.eval (x:K) • sharpPrefixFibreRead A cut x w := by
  ext i
  by_cases early : i.val < cut
  · have label : nodes A i.val=(x:K) := congrArg Subtype.val i.property
    simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,sharpPrefixFibreRead_apply,
      ite_eq_left early,Pi.one_apply,mul_one,label] using pointwise i.val early
  · simp [sharpPrefixFibreRead_apply,early]

#print axioms sharp_blockMatch_iff_fibre_read
#print axioms actual_all_raw_prefix_local_two_read_span
#print axioms sharp_paid_shadow_fibre_relation

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
