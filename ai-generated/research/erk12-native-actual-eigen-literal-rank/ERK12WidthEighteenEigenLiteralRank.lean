module

public import ERK12WidthEighteenEigenLiteralPaid
public import ERK12WidthEighteenAffineUnrepairedPairing

@[expose] public section

/-! # Exact rank-one and rank-two reverse rooms of the physical terminal fold -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The reduced ninth tree space cannot become clock invariant: its
true literal readback intertwines the clock and identifies original E9. -/
theorem eigen_literal_ninth_clock_escape
    (strict : ∀ i j,i≤j → A i j=0) {x : Fin 17} (frame : EigenLiteralFrame A b x)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    let B := prefixMatrix A (Nat.le_succ 17)
    ¬(treeSpace B 9).map (diag (nodes B))≤treeSpace B 9 := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let F : (Fin 18→K) →ₗ[K] (Fin 17→K) := prefixRestrict (Nat.le_succ 17)
  let S := literalTerminalCopy (K:=K) x
  change ¬(treeSpace B 9).map (diag (nodes B))≤treeSpace B 9
  intro inv
  apply escape
  apply annih_map_diag
  intro v h
  have copied : S (F v)=v := literalTerminalCopy_restrict x _
    (frame.exactRead _ (treeSpace_mono _ (by decide : 9≤10) h))
  have q : F v∈treeSpace B 9 := by
    apply (eigen_literal_copy_grade_iff strict frame (by decide : 9≤10) (F v)).mpr
    change S (F v)∈treeSpace A 9
    rw [copied]
    exact h
  have fq : S (diag (nodes B) (F v))∈treeSpace A 9 :=
    (eigen_literal_copy_grade_iff strict frame (by decide) _).mp (inv (Submodule.mem_map_of_mem q))
  have eq : nodes B=F (nodes A) := by
    simpa only [Φ,one_mul] using Φ_prefix strict (Nat.le_succ 17) (.leaf ◂ .leaf)
  have dd : S (diag (F (nodes A)) (F v))=diag (nodes A) (S (F v)) :=
    literalTerminalCopy_diag x frame.sameClock (F v)
  rw [eq,dd,copied] at fq
  exact fq

/-- In the actual noninvariant fold, the first reflected row spans the
whole reduced ninth dual, and its first clock mark adds the only
new independent direction in the eighth dual. -/
theorem actual_eigen_literal_reverse_shape
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    {x : Fin 17} (frame : EigenLiteralFrame A b x)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    let B := prefixMatrix A (Nat.le_succ 17)
    let w := literalTerminalFold x b
    let d := firstSeed B w
    annih (treeSpace B 9)=(K∙d) ∧
      annih (treeSpace B 8)=(K∙d) ⊔ (K∙diag (reflectedClock B) d) ∧
      (∀ v, row d v=0 ↔ v∈treeSpace B 9) := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let w := literalTerminalFold x b
  let d := firstSeed B w
  let j := Fin.last 16
  let E := treeSpace B 9
  let V := treeSpace B 8
  let Y := diag (reflectedClock B)
  let L := K∙d
  have ord := actual_eigen_literal_first_and_last strict ho frame
  have E9 : finrank K E=16 := by
    rw [show E=treeSpace B 9 from rfl,eigen_literal_grade_rank strict frame (by decide : 9≤10)]
    exact (actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned).rankNine
  have E8 : finrank K V=15 := by
    rw [show V=treeSpace B 8 from rfl,eigen_literal_grade_rank strict frame (by decide : 8≤10)]
    exact (actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned).rankEight
  have r9 : finrank K (annih E)=1 := by
    have h := finrank_annih E
    rw [E9,Fintype.card_fin] at h
    omega
  have r8 : finrank K (annih V)=2 := by
    have h := finrank_annih V
    rw [E8,Fintype.card_fin] at h
    omega
  have D : d∈annih E := actual_eigen_literal_reflected_annih strict ho frame (by decide) (by decide : 9+0+2≤12)
  have dn : d≠0 := by
    have h : d=(-b (Fin.last 17)) • literalTerminalDiscrepancy A x := ord.1
    intro z
    have p := congrFun h j
    change d j= -(b (Fin.last 17))*literalTerminalDiscrepancy A x j at p
    rw [z,Pi.zero_apply] at p
    exact (mul_ne_zero (neg_ne_zero.mpr (actual_width_eighteen_last_physical_weight_ne_zero strict ho))
      ord.2.2.2.1) p.symm
  have dimL : finrank K L=1 := finrank_span_singleton dn
  have eq : annih E=L := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr D)
    rw [dimL,r9]
  have ker (v : Fin 17→K) : row d v=0 ↔ v∈E := by
    constructor
    · intro z
      rw [←annih_annih E]
      apply mem_annih.mpr
      intro m hm
      rw [eq] at hm
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
      rw [row_apply,dotProduct_comm,smul_dotProduct,←row_apply,z,smul_zero]
    · exact fun h=>mem_annih.mp D _ h
  have newD : Y d∈annih V := by
    apply mem_annih.mpr
    intro v hv
    change row (diag (reflectedClock B) d) v=0
    rw [row_diag]
    exact mem_annih.mp D _ (reflectedClock_treeSpace B 8 hv)
  have noMark : Y d∉L := by
    intro h
    obtain ⟨a,own⟩ := Submodule.mem_span_singleton.mp h
    apply eigen_literal_ninth_clock_escape strict frame escape
    rintro _ ⟨v,hv,rfl⟩
    apply (ker _).mp
    have move : row d (Y v)=0 := by
      rw [show row d (Y v)=row (Y d) v from (row_diag _ _ _).symm,←own]
      simp only [row_apply,smul_dotProduct,smul_eq_mul]
      rw [←row_apply,(ker _).mpr hv,mul_zero]
    have cEq : diag (nodes B) v=v-Y v := by
      funext i
      simp only [Y,diag_apply,Pi.sub_apply,reflectedClock,Pi.one_apply,sub_mul,one_mul]
      ring
    rw [cEq,map_sub,(ker _).mpr hv,move,sub_self]
  have cap : L ⊔ K∙Y d≤annih V := sup_le
    (by rw [←eq]; exact annih_antitone (treeSpace_mono B (by decide : 8≤9)))
    ((Submodule.span_singleton_le_iff_mem ..).mpr newD)
  have eq8 : annih V=L ⊔ K∙Y d := by
    symm
    apply Submodule.eq_of_le_of_finrank_le cap
    rw [Submodule.finrank_sup_span_singleton noMark,dimL,r8]
  exact ⟨eq,eq8,ker⟩

/-- In the genuine literal fold, a single-clock ninth-grade column
already lies in reduced grade six. The first drop uses the actual
noninvariance; the two later drops use the measured original flag. -/
theorem actual_eigen_literal_ninth_clock_drops_six
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    {x : Fin 17} (frame : EigenLiteralFrame A b x)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    {u : Fin 17→K} (u9 : u∈treeSpace (prefixMatrix A (Nat.le_succ 17)) 9) {a : K}
    (eu : diag (nodes (prefixMatrix A (Nat.le_succ 17))) u=a • u) :
    u∈treeSpace (prefixMatrix A (Nat.le_succ 17)) 6 := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let v := literalTerminalCopy x u
  let F : (Fin 18→K) →ₗ[K] (Fin 17→K) := prefixRestrict (Nat.le_succ 17)
  have cover : v∈treeSpace A 9 := (eigen_literal_copy_grade_iff strict frame (by decide) u).mp u9
  have newC : nodes B=F (nodes A) := by
    simpa only [Φ,one_mul] using Φ_prefix strict (Nat.le_succ 17) (.leaf ◂ .leaf)
  have vEig : diag (nodes A) v=a • v := by
    have e := literalTerminalCopy_diag x frame.sameClock u
    change literalTerminalCopy x (diag (F (nodes A)) u)=diag (nodes A) v at e
    rw [←newC,eu] at e
    rw [←e]
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [literalTerminalCopy_tail_apply,Pi.smul_apply,v]
    · simp only [literalTerminalCopy_prefix_apply,Pi.smul_apply,v]
  have nInv : ¬(treeSpace A 9).map (diag (nodes A))≤treeSpace A 9 := by
    intro h
    exact escape (annih_map_diag (Submodule.map_le_iff_le_comap.mp h))
  have r := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have ranks : finrank K (treeSpace A 9)=finrank K (treeSpace A 8)+1 := by
    change WidthTreeRank A 9=WidthTreeRank A 8+1
    rw [r.rankNine,r.rankEight]
  have v8 := clock_eigen_drops_one_rank (treeSpace_mono A (by decide : 8≤9))
    (Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A 8)) ranks nInv cover vEig
  have v6 := actual_minimum_clock_eigen_grade_eight_in_six strict ho f6 nonaligned v8 vEig
  exact (eigen_literal_copy_grade_iff strict frame (by decide) u).mpr v6

#print axioms eigen_literal_ninth_clock_escape
#print axioms actual_eigen_literal_reverse_shape
#print axioms actual_eigen_literal_ninth_clock_drops_six

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
