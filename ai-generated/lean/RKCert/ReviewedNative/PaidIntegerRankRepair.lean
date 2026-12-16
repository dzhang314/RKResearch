module

public import RKCert.ReviewedNative.PaidLocalizationTwoBank
public import RKCert.ReviewedNative.MatrixEvaluationRank
import RKCert.ReviewedNative.MatrixRowCompletion
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Repair at most one lost evaluation rank with a single extra row -/

namespace RKResearch.Certified.PaidIntegerRankRepair

open Module
open PaidRingMomentDecoder SDIRKInterpolationLayer MatrixEvaluationRank
open scoped Matrix

variable {p : ℕ}
local notation "AP" => FactorialLocalization p

private theorem localization_intCast (a : ℤ) : algebraMap ℤ AP a = (a : AP) := by
  exact map_intCast (algebraMap ℤ AP) a

/-- A rationally independent row set has only finitely many deficient
maximal fibres. Use a *virtual* rational grid completion, not a choice
of rectangular minors or any extra physical evaluations. One nonzero
integer numerator belongs to every deficient maximal ideal. -/
private theorem exists_integer_cover {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) AP) (f : AP →+* ℚ) (width : Fintype.card m ≤ d)
    (full : (M.map f).rank = Fintype.card m) :
    ∃ a : ℤ, a≠0 ∧ ∀ I : Ideal AP, I.IsMaximal →
      (M.map (Ideal.Quotient.mk I)).rank < Fintype.card m → (a : AP) ∈ I := by
  classical
  let t := Fintype.card m
  let rel : Fin t ≃ m := (Fintype.equivFin m).symm
  let taken := M.submatrix rel id
  let grid : Fin d → ℚ := fun i => (i.val : ℚ)
  have distinct : Function.Injective grid := fun _ _ same => Fin.ext (Nat.cast_injective same)
  have oldLI := independent_rows_of_rank_height (M.map f) full
  have li : LinearIndependent ℚ (taken.map f).row := oldLI.comp rel rel.injective
  obtain ⟨pick, rank⟩ := MatrixRowCompletion.exists_mulVec_injective_completion
    (taken.map f) (evalRow d ∘ grid) li (span_evalRow_eq_top grid distinct)
  let clock : Fin (d-t) → AP := fun i => ((pick i).val : AP)
  let stack := evalStack taken clock
  have inj : Function.Injective (stack.map f).mulVec := by
    rw [evalStack_map, show f ∘ clock = grid ∘ pick from funext (fun i => map_natCast f _)]
    exact rank
  let e : Fin d ≃ Fin t ⊕ Fin (d-t) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le width))).symm
  let square := stack.submatrix e id
  have sqinj : Function.Injective (square.map f).mulVec := by
    intro x y same
    apply inj
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun same j
  have unit := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp sqinj)
  have detLive : square.det ≠ 0 := by
    intro dead
    apply unit.ne_zero
    change (f.mapMatrix square).det = 0
    rw [← RingHom.map_det, dead, f.map_zero]
  obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj (p.factorial : ℤ) square.det
  have pay := IsLocalization.Away.algebraMap_isUnit (S:=AP) (p.factorial : ℤ)
  have live : a≠0 := by
    intro dead
    apply detLive
    apply (pay.pow n).mul_right_cancel
    rw [zero_mul, eq, dead, map_zero]
  refine ⟨a,live, fun I maximal short => ?_⟩
  by_contra outside
  have detOutside : square.det ∉ I := by
    intro hit
    apply outside
    rw [← localization_intCast, ← eq]
    exact I.mul_mem_right _ hit
  let _ := @Ideal.Quotient.field AP _ I maximal
  let g := Ideal.Quotient.mk I
  have detg : (square.map g).det ≠ 0 := by
    change (g.mapMatrix square).det ≠ 0
    rw [← RingHom.map_det]
    exact fun zero => detOutside (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have liSquare := Matrix.linearIndependent_rows_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr detg))
  let keep : m → Fin d := e.symm ∘ Sum.inl ∘ rel.symm
  have keepInj : Function.Injective keep :=
    e.symm.injective.comp (Sum.inl_injective.comp rel.symm.injective)
  have exactRows : (square.map g).row ∘ keep = (M.map g).row := by
    funext i j
    change g (stack (e (e.symm (Sum.inl (rel.symm i)))) j) = g (M i j)
    rw [Equiv.apply_symm_apply]
    change g (M (rel (rel.symm i)) j) = g (M i j)
    rw [Equiv.apply_symm_apply]
  have liM : LinearIndependent (AP ⧸ I) (M.map g).row :=
    exactRows ▸ liSquare.comp keep keepInj
  exact (Nat.lt_irrefl _) (liM.rank_matrix ▸ short)

/-- Contract the finitely many bad maximal ideals to Z, then lift the
chosen *integer* residues by CRT in Z. Every bad contraction is
nonzero because it contains the fixed nonzero integer. -/
private theorem exists_integer_CRT {bad : Set (Ideal AP)} (finite : bad.Finite)
    (maximal : ∀ I : bad, I.val.IsMaximal) {a : ℤ} (nonzero : a≠0)
    (support : ∀ I : bad, (a : AP) ∈ I.val) (target : bad → ℤ) :
    ∃ c : ℤ, ∀ I : bad,
      Ideal.Quotient.mk I.val (c : AP) = Ideal.Quotient.mk I.val (target I : AP) := by
  classical
  let _ : Fintype bad := finite.fintype
  let J (I : bad) : Ideal ℤ := I.val.under ℤ
  have Jmax (I : bad) : (J I).IsMaximal := by
    let _ : I.val.IsPrime := (maximal I).isPrime
    let _ : (J I).IsPrime := Ideal.IsPrime.under ℤ I.val
    apply Ring.HasFiniteQuotients.maximalOfPrime
    intro zero
    have mem : a∈J I := by
      change algebraMap ℤ AP a∈I.val
      rw [localization_intCast]
      exact support I
    rw [zero] at mem
    exact nonzero (Ideal.mem_bot.mp mem)
  have Jinj : Function.Injective J := by
    intro I I' same
    apply Subtype.ext
    have lifted := congrArg (Ideal.map (algebraMap ℤ AP)) same
    simpa only [J, IsLocalization.map_under (Submonoid.powers (p.factorial : ℤ)) AP] using lifted
  have comaximal : Pairwise (fun I I' : bad => IsCoprime (J I) (J I')) := by
    intro I I' ne
    let _ : (J I).IsMaximal := Jmax I
    let _ : (J I').IsMaximal := Jmax I'
    exact Ideal.isCoprime_of_isMaximal (fun eq => ne (Jinj eq))
  obtain ⟨c, lift⟩ := Ideal.pi_quotient_surjective comaximal
    (fun I => Ideal.Quotient.mk (J I) (target I))
  refine ⟨c, fun I => (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I:=I.val) _ _).mpr ?_⟩
  rw [← Int.cast_sub]
  rw [← localization_intCast]
  change c-target I ∈ J I
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I:=J I) _ _).mp (lift I)

/-- A single integer evaluation can repair every currently deficient
maximal fibre at once. If a rational row direction is still available,
the same evaluation also grows the rational row span. -/
theorem exists_integer_evaluation_repair {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) AP) (f : AP →+* ℚ) (width : Fintype.card m≤d) (gridPaid : d≤p+1)
    (full : (M.map f).rank = Fintype.card m) :
    ∃ c : ℤ,
      (∀ I : Ideal AP, I.IsMaximal →
        (M.map (Ideal.Quotient.mk I)).rank < Fintype.card m →
        evalRow d (Ideal.Quotient.mk I (c : AP)) ∉
          Submodule.span (AP ⧸ I) (Set.range (M.map (Ideal.Quotient.mk I)).row)) ∧
      (Fintype.card m < d → evalRow d (c : ℚ) ∉
        Submodule.span ℚ (Set.range (M.map f).row)) := by
  classical
  obtain ⟨a,live,support⟩ := exists_integer_cover M f width full
  let bad : Set (Ideal AP) := {I | I.IsMaximal ∧ (M.map (Ideal.Quotient.mk I)).rank < Fintype.card m}
  have hit (I : bad) : (a : AP) ∈ I.val := support I.val I.property.1 I.property.2
  have castLive : (a : AP)≠0 := by
    intro zero
    apply live
    exact Int.cast_injective (by simpa only [map_intCast, map_zero, Int.cast_zero] using congrArg f zero)
  have finite : bad.Finite :=
    (finite_ideals_containing_localized_nonzero (Submonoid.powers (p.factorial : ℤ)) castLive).subset
      (fun I mem => support I mem.1 mem.2)
  have candidates (I : bad) : ∃ x : ℤ,
      evalRow d (Ideal.Quotient.mk I.val (x : AP)) ∉
        Submodule.span (AP ⧸ I.val) (Set.range (M.map (Ideal.Quotient.mk I.val)).row) := by
    let _ := @Ideal.Quotient.field AP _ I.val I.property.1
    let g := Ideal.Quotient.mk I.val
    have pay : IsUnit (p.factorial : AP ⧸ I.val) := by
      simpa only [map_natCast] using (factorialLocalization_paid p).map g
    let grid : Fin d → AP ⧸ I.val := fun i => (i.val : AP ⧸ I.val)
    have distinct : Function.Injective grid := by
      intro i j same
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · have h := grid_separated pay gridPaid i j lt
        exact h.ne_zero (sub_eq_zero.mpr same.symm)
      · have h := grid_separated pay gridPaid j i gt
        exact h.ne_zero (sub_eq_zero.mpr same)
    have low : finrank (AP ⧸ I.val) (Submodule.span (AP ⧸ I.val) (Set.range (M.map g).row))<d := by
      rw [← Matrix.rank_eq_finrank_span_row]
      exact I.property.2.trans_le width
    obtain ⟨i, outside⟩ := exists_evalRow_notMem grid distinct _ low
    refine ⟨(i.val : ℤ), ?_⟩
    have eq : g ((i.val : ℤ) : AP) = grid i := by
      rw [Int.cast_natCast]
      exact map_natCast g _
    change evalRow d (g ((i.val : ℤ) : AP)) ∉ _
    rw [eq]
    exact outside
  choose target targetGood using candidates
  obtain ⟨c, matchClock⟩ := exists_integer_CRT finite (fun I => I.property.1) live hit target
  have correct (j : ℤ) (I : Ideal AP) (maximal : I.IsMaximal)
      (short : (M.map (Ideal.Quotient.mk I)).rank < Fintype.card m) :
      evalRow d (Ideal.Quotient.mk I ((c+j*a : ℤ) : AP)) ∉
        Submodule.span (AP ⧸ I) (Set.range (M.map (Ideal.Quotient.mk I)).row) := by
    let J : bad := ⟨I, maximal, short⟩
    have shiftToC : Ideal.Quotient.mk I ((c+j*a : ℤ) : AP) = Ideal.Quotient.mk I (c : AP) := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I:=I) _ _).mpr
      rw [Int.cast_add, Int.cast_mul, add_sub_cancel_left]
      exact I.mul_mem_left _ (hit J)
    rw [shiftToC.trans (matchClock J)]
    exact targetGood J
  by_cases room : Fintype.card m < d
  · let grid : Fin d → ℚ := fun j => ((c+(j.val : ℤ)*a : ℤ) : ℚ)
    have distinct : Function.Injective grid := by
      intro i j same
      apply Fin.ext
      have asInt : c+(i.val : ℤ)*a=c+(j.val : ℤ)*a := Int.cast_injective same
      have indexes := mul_right_cancel₀ live (add_left_cancel asInt)
      omega
    have low : finrank ℚ (Submodule.span ℚ (Set.range (M.map f).row))<d := by
      rw [← Matrix.rank_eq_finrank_span_row, full]
      exact room
    obtain ⟨j,outside⟩ := exists_evalRow_notMem grid distinct _ low
    exact ⟨c+(j.val : ℤ)*a, correct _, fun _ => outside⟩
  · refine ⟨c, ?_, fun h => (room h).elim⟩
    simpa only [zero_mul, add_zero] using correct 0

private theorem integerStack_map {S m σ : Type*} [Ring S] {d : ℕ}
    (g : AP →+* S) (M : Matrix m (Fin d) AP) (x : σ → ℤ) :
    (evalStack M (fun i => (x i : AP))).map g =
      evalStack (M.map g) (fun i => (x i : S)) := by
  rw [evalStack_map]
  have mapClocks : g ∘ (fun i => (x i : AP)) = (fun i => (x i : S)) :=
    funext (fun i => map_intCast g (x i))
  rw [mapClocks]

private theorem integerStack_map_snoc {S m : Type*} [Ring S] {d k : ℕ}
    (g : AP →+* S) (M : Matrix m (Fin d) AP) (x : Fin k → ℤ) (c : ℤ) :
    (evalStack M (fun i => ((Fin.snoc (α:=fun _ => ℤ) x c i : ℤ) : AP))).map g =
      evalStack (M.map g) (Fin.snoc (fun i => (x i : S)) (c : S)) := by
  rw [integerStack_map]
  have mapClocks (i : Fin (k+1)) : ((Fin.snoc (α:=fun _ => ℤ) x c i : ℤ) : S) =
      Fin.snoc (α:=fun _ => S) (fun j => (x j : S)) (c : S) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  rw [funext mapClocks]

/-- Before the square endpoint, add one genuine integer evaluation
while retaining rational full row rank and at most one missing
residue rank. At the square endpoint only the residue repair
conclusion is used; no impossible extra rational rank is charged. -/
theorem exists_evaluation_oneDefect_step {m : Type*} [Fintype m] {d k : ℕ}
    (M : Matrix m (Fin d) AP) (f : AP →+* ℚ) (gridPaid : d≤p+1) (x : Fin k → ℤ)
    (height : Fintype.card m+k≤d)
    (full : ((evalStack M (fun i => (x i : AP))).map f).rank = Fintype.card m+k)
    (defect : ∀ I : Ideal AP, I.IsMaximal → Fintype.card m+k ≤
      ((evalStack M (fun i => (x i : AP))).map (Ideal.Quotient.mk I)).rank+1) :
    ∃ c : ℤ,
      (∀ I : Ideal AP, I.IsMaximal → Fintype.card m+k ≤
        ((evalStack M (fun i => ((Fin.snoc (α:=fun _ => ℤ) x c i : ℤ) : AP))).map (Ideal.Quotient.mk I)).rank) ∧
      (Fintype.card m+k<d →
        ((evalStack M (fun i => ((Fin.snoc (α:=fun _ => ℤ) x c i : ℤ) : AP))).map f).rank = Fintype.card m+k+1) := by
  let A := evalStack M (fun i => (x i : AP))
  have hA : Fintype.card (m ⊕ Fin k)≤d := by simpa only [Fintype.card_sum, Fintype.card_fin] using height
  have rA : (A.map f).rank = Fintype.card (m ⊕ Fin k) := by
    simpa only [A, Fintype.card_sum, Fintype.card_fin] using full
  obtain ⟨c, repair, growth⟩ := exists_integer_evaluation_repair A f hA gridPaid rA
  refine ⟨c, ?_, ?_⟩
  · intro I maximal
    let _ := @Ideal.Quotient.field AP _ I maximal
    let g := Ideal.Quotient.mk I
    have near : Fintype.card m+k ≤ (evalStack (M.map g) (fun i => (x i : AP ⧸ I))).rank+1 := by
      simpa only [g, integerStack_map] using defect I maximal
    rw [integerStack_map_snoc]
    by_cases short : (evalStack (M.map g) (fun i => (x i : AP ⧸ I))).rank < Fintype.card m+k
    · have short' : (A.map g).rank < Fintype.card (m ⊕ Fin k) := by
        simpa only [A, integerStack_map, Fintype.card_sum, Fintype.card_fin] using short
      have outside := repair I maximal short'
      simp only [A, integerStack_map] at outside
      have chosen : Ideal.Quotient.mk I (c : AP) = (c : AP ⧸ I) := map_intCast _ _
      rw [chosen] at outside
      rw [rank_evalStack_snoc_of_notMem _ _ _ outside]
      exact near
    · exact (Nat.le_of_not_gt short).trans (rank_evalStack_snoc_mono _ _ _)
  · intro room
    have outside := growth (by simpa only [Fintype.card_sum, Fintype.card_fin] using room)
    simp only [A, integerStack_map] at outside
    rw [integerStack_map_snoc, rank_evalStack_snoc_of_notMem _ _ _ outside]
    congr 1
    simpa only [integerStack_map] using full

/-- Complete a bank with h+1 integer clocks, where h is the initial
deficit. The bank's original rows must be independent rationally and
in every maximal fibre. The h choices before the spare maintain the
one-defect invariant; the final integer choice repairs the remaining
fibres. No fixed unit minor is used. -/
theorem exists_oneSpare_integer_evaluations {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) AP) (f : AP →+* ℚ) (width : Fintype.card m≤d) (gridPaid : d≤p+1)
    (initial : (M.map f).rank = Fintype.card m)
    (residue : ∀ I : Ideal AP, I.IsMaximal → (M.map (Ideal.Quotient.mk I)).rank = Fintype.card m) :
    let h := d-Fintype.card m
    ∃ x : Fin (h+1) → ℤ, ∃ L : Matrix (Fin d) (m ⊕ Fin (h+1)) AP,
      L * evalStack M (fun i => (x i : AP)) = 1 := by
  let h := d-Fintype.card m
  have done : Fintype.card m+h=d := Nat.add_sub_of_le width
  have ladder (k : ℕ) (within : k≤h) :
      ∃ x : Fin k → ℤ,
        ((evalStack M (fun i => (x i : AP))).map f).rank = Fintype.card m+k ∧
        ∀ I : Ideal AP, I.IsMaximal → Fintype.card m+k ≤
          ((evalStack M (fun i => (x i : AP))).map (Ideal.Quotient.mk I)).rank+1 := by
    induction k with
    | zero =>
      refine ⟨Fin.elim0, ?_, ?_⟩
      · rw [integerStack_map, rank_evalStack_empty, Nat.add_zero, initial]
      · intro I maximal
        let _ := @Ideal.Quotient.field AP _ I maximal
        rw [integerStack_map, rank_evalStack_empty, Nat.add_zero, residue I maximal]
        exact Nat.le_succ _
    | succ k ih =>
      obtain ⟨x, full, defect⟩ := ih (by omega)
      obtain ⟨c, fibre, ration⟩ := exists_evaluation_oneDefect_step M f gridPaid x (by omega) full defect
      refine ⟨Fin.snoc x c, ration (by omega), fun I maximal => ?_⟩
      have step := fibre I maximal
      omega
  obtain ⟨x, full, defect⟩ := ladder h le_rfl
  obtain ⟨c, repair, _⟩ := exists_evaluation_oneDefect_step M f gridPaid x done.le full defect
  refine ⟨Fin.snoc x c, ResidueMatrixSplit.exists_leftInverse_of_residue_injective _ ?_⟩
  intro I maximal
  let _ := @Ideal.Quotient.field AP _ I maximal
  apply mulVec_injective_of_rank_width
  have upper := ((evalStack M (fun i => ((Fin.snoc (α:=fun _ => ℤ) x c i : ℤ) : AP))).map
    (Ideal.Quotient.mk I)).rank_le_card_width
  rw [Fintype.card_fin] at upper
  have low := repair I maximal
  exact upper.antisymm (by omega)

end RKResearch.Certified.PaidIntegerRankRepair
