module
public import ERK12NativeAnchoredQuinticModelEquality
public import ERK12NativeAnchoredScalarSurjection
public import ERK12NativeCardinalDegree
public import ERK12NativeMissingSupportLinearFlag
public import ERK12NativeFixedCompletionJacobi

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A small but nonempty active set can realize a single
literal cardinal input, which cannot vanish after the paid
primitive at any missing fixed model row. -/
theorem anchored_small_active_cardinal_exit
    (M : Finset K) (five : M.card=5) (model : ∀ x ∈ M,originalLobattoClockD x=0)
    (x0 : ∀ x ∈ M,x≠0) (z : K→K) (a : K) (s : ℕ) (S : Finset K)
    (sub : S⊆M) (support : ∀ x ∈ M,x∈S ↔ z x≠0) (nonempty : S.Nonempty)
    (small : S.card ≤ s+1) {y : K} (ym : y∈M) (dead : z y=0)
    (paid : ∀ P : K[X],P.natDegree ≤ s → ∃ T : K[X],T.natDegree ≤ s ∧
      ∀ x ∈ M,(primitive (anchoredGridInput M z P)).eval x=(x-a)*z x*T.eval x) :
    False := by
  obtain ⟨g,gs⟩ := nonempty
  let P : K[X] := Lagrange.interpolate S id (fun x=>(cardinalInput g).eval x/z x)
  have pd : P.natDegree ≤ s := by
    by_cases pz : P=0
    · simp [pz]
    have d := Lagrange.degree_interpolate_lt (s:=S) (v:=id)
      (fun x : K=>(cardinalInput g).eval x/z x) (Set.injOn_id (S:Set K))
    change P.degree<(S.card:WithBot ℕ) at d
    have dd := (natDegree_lt_iff_degree_lt pz).mpr d
    omega
  have value (x : K) (xs : x∈S) : P.eval x=(cardinalInput g).eval x/z x :=
    Lagrange.eval_interpolate_at_node (s:=S) (v:=id)
      (fun x : K=>(cardinalInput g).eval x/z x) (Set.injOn_id (S:Set K)) xs
  have eq : anchoredGridInput M z P=cardinalInput g := by
    apply anchored_quintics_equal_of_five_model_reads M five x0
      (anchored_grid_input_degree M five z P) (cardinal_input_degree g)
      (anchored_grid_input_zero M z P) (cardinal_input_anchored g)
    intro x xm
    rw [anchored_grid_input_val M z P xm (x0 x xm)]
    by_cases xs : x∈S
    · rw [value x xs,mul_comm]
      exact div_mul_cancel₀ _ ((support x xm).mp xs)
    · have xg : x≠g := fun e=>xs (e.symm ▸ gs)
      have zx : z x=0 := not_not.mp (fun nz=>xs ((support x xm).mpr nz))
      rw [zx,zero_mul,cardinal_input_other_zero g x xg (model g (sub gs)) (model x xm)]
  obtain ⟨T,_,reads⟩ := paid P pd
  have read := reads y ym
  rw [eq,dead,mul_zero,zero_mul] at read
  exact cardinal_input_primitive_nonzero g y (model g (sub gs)) (model y ym) read

/-- No genuinely partial support survives at a literal paid
linear transition, even without an ordered field. The empty
support possibility is intentionally left to chronology. -/
theorem anchored_linear_partial_support_exit
    (M : Finset K) (five : M.card=5) (model : ∀ x ∈ M,originalLobattoClockD x=0)
    (x0 : ∀ x ∈ M,x≠0) (z : K→K) (a : K)
    {g y : K} (gm : g∈M) (active : z g≠0) (ym : y∈M) (dead : z y=0)
    (paid : ∀ P : K[X],P.natDegree ≤ 1 → ∃ T : K[X],T.natDegree ≤ 1 ∧
      ∀ x ∈ M,(primitive (anchoredGridInput M z P)).eval x=(x-a)*z x*T.eval x) :
    False := by
  let S := M.filter (fun x=>z x≠0)
  have sub : S⊆M := Finset.filter_subset _ _
  have sg : g∈S := Finset.mem_filter.mpr ⟨gm,active⟩
  have support (x : K) (xm : x∈M) : x∈S ↔ z x≠0 :=
    ⟨fun hx=>(Finset.mem_filter.mp hx).2,fun nz=>Finset.mem_filter.mpr ⟨xm,nz⟩⟩
  by_cases small : S.card≤2
  · exact anchored_small_active_cardinal_exit M five model x0 z a 1 S sub support ⟨g,sg⟩
      small ym dead paid
  have three : 3≤S.card := by omega
  have nz (x : K) (xs : x∈S) : z x≠0 := (support x (sub xs)).mp xs
  obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family M five x0 z a 1 S sub
    (by omega) nz paid
  let D := fixedCompletionD (K:=K)
  have droot (x : K) (xm : x∈M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  exact missing_support_linear_scalar_flag_false five sub three D
    fixed_completion_D_monic fixed_completion_D_degree droot x0
    (fun x xm=>fixed_completion_D_simple x (droot x xm)) nz ym dead F

#print axioms anchored_small_active_cardinal_exit
#print axioms anchored_linear_partial_support_exit
end
end RKResearch.Certified.Graded.ERK12
end
