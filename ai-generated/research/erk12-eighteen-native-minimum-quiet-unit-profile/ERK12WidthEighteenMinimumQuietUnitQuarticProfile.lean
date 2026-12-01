module
public import ERK12WidthEighteenMinimumRawQuinticRowFit
public import ERK12WidthEighteenMinimumThreeUnitLobattoGrid
public import ERK12SupportedNodalCovector

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock CardinalPair
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- True quartic products with h annihilate the original E5. -/
theorem actual_minimum_h_times_quartic_annihilates (ho : HasOrder 12 A b)
    {w : Fin 18→K} (w4 : w∈zeroSpace A 4) :
    diag (quadraticSeed A b) w∈annih (treeSpace A 5) := by
  apply mem_annih.mpr
  intro v hv
  rw [show diag (quadraticSeed A b) w=diag w (quadraticSeed A b)
    by ext i; simp only [diag_apply,mul_comm],row_diag]
  have p := treeSpace_mul (zeroSpace_le_treeSpace A 4 w4) hv
  change diag w v∈treeSpace A 9 at p
  exact reflectedStageRow_treeSpace ho 9 1 (by decide) p

/-- Once the original living unit h rows are quiet, every genuine
raw quartic head escaping U has an exact four-root model drawn
from the original six off-unit Lobatto values. This binds the
forward omitted-clock tape to a literal paid profile. -/
theorem actual_minimum_quiet_unit_quartic_profile
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    {v : Fin 18→K} (v4 : v∈zeroSpace A 4) (vraw : v∈ghostSpace b) (out : v∉U)
    (quiet : ∀ i∈minimumLivingUnit A b,quadraticSeed A b i=0)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧ reflectedClock A i=a) :
    ∃ S : Finset K, S.card=4 ∧ (∀ x∈S,x=0∨originalLobattoClockD x=0) ∧
      ∃ P : K[X],P≠0 ∧ P.natDegree≤4 ∧ P=C P.leadingCoeff*nodalHull S ∧
      ∀ i,quadraticSeed A b i * (P.eval (nodes A i)-v i)=0 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let R := minimumLivingOffUnit A b
  obtain ⟨b0,_,six,inj⟩ := actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three
  have paid := actual_minimum_h_times_quartic_annihilates ho v4
  obtain ⟨Q,dQ,raw⟩ := actual_minimum_quintic_annihilator_raw_fit strict ho f6 D F paid
  let Lm := weightedEval y h Q-diag h v
  have Lpay : Lm∈annih (treeSpace A 5) := by
    have inB : weightedEval y h Q∈weightedBand y h 5 := mem_weightedBand.mpr ⟨Q,dQ,rfl⟩
    exact (annih (treeSpace A 5)).sub_mem (actual_minimum_delayed_h_five_marks_paid D inB) paid
  have support (i : Fin 18) (outside : i∉R) : Lm i=0 := by
    change weightedEval y h Q i-diag h v i=0
    rw [weightedEval_apply,diag_apply]
    by_cases bi : b i=0
    · have i0 : i≠0 := fun e=>b0 (e ▸ bi)
      exact sub_eq_zero.mpr (raw i i0 bi).symm
    · have unit : nodes A i=1 := by
        by_contra c
        exact outside ((minimum_mem_living_off_unit i).mpr ⟨bi,c⟩)
      have zero : h i=0 := quiet i ((minimum_mem_living_unit i).mpr ⟨bi,unit⟩)
      rw [zero,mul_zero,zero_mul,sub_self]
  have lz : Lm=0 := actual_small_supported_nodal_covector_zero R six.le inj Lpay support
  let P := Q.comp (C (1:K)-X)
  have matchP (i : Fin 18) : P.eval (nodes A i)=Q.eval (y i) := by
    simp only [P,eval_comp,eval_sub,eval_C,eval_X]
    rfl
  have read (i : Fin 18) : h i*(P.eval (nodes A i)-v i)=0 := by
    have atI := congrFun lz i
    change weightedEval y h Q i-diag h v i=0 at atI
    rw [weightedEval_apply,diag_apply] at atI
    rw [matchP,mul_sub,mul_comm (h i) (Q.eval (y i))]
    exact atI
  have pNz : P≠0 := by
    intro g
    apply out
    apply actual_minimum_silent_sextic_in_core strict ho F Head
      (zeroSpace_mono A (by decide : 4≤6) v4)
    intro i
    have e := read i
    rw [g,eval_zero,zero_sub,mul_neg,neg_eq_zero] at e
    exact e
  have dd : Q.natDegree≤4 := by
    by_cases gone : Q=0
    · simp [gone]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt gone).mpr dQ)
  have dP : P.natDegree≤4 := by
    apply natDegree_comp_le.trans
    have a : (C (1:K)-X).natDegree≤1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul dd a).trans (by decide)
  let S := T.image (fun x=>(1:K)-x)
  have reflect : Function.Injective (fun x : K=>(1:K)-x) := by
    intro a b equal
    change (1:K)-a=1-b at equal
    rw [←sub_sub_cancel (1:K) a,equal,sub_sub_cancel]
  have card : S.card=T.card := Finset.card_image_of_injective _ reflect
  have owner (x : K) (inS : x∈S) : ∃ i∈R,quadraticSeed A b i≠0 ∧ nodes A i=x := by
    obtain ⟨a,ma,defn⟩ := Finset.mem_image.mp inS
    obtain ⟨i,bi,off,hi,e⟩ := active a ma
    change (1:K)-nodes A i=a at e
    change (1:K)-a=x at defn
    have ce : nodes A i=x := by rw [←defn,←e,sub_sub_cancel]
    exact ⟨i,(minimum_mem_living_off_unit i).mpr ⟨bi,off⟩,hi,ce⟩
  have roots (x : K) (inS : x∈S) : P.eval x=0 := by
    obtain ⟨i,iR,hs,c⟩ := owner x inS
    have iz := (mul_eq_zero.mp (mem_ghostSpace.mp vraw i)).resolve_left ((minimum_mem_living_off_unit i).mp iR).1
    have atI := (mul_eq_zero.mp (read i)).resolve_left hs
    rw [iz,sub_zero,c] at atI
    exact atI
  have eqCard : S.card=4 := by
    have ge : 4≤S.card := card.symm ▸ four
    by_contra bad
    have gt : P.natDegree<S.card := by omega
    exact pNz (eq_zero_of_degree_lt_of_eval_finset_eq_zero S
      ((degree_le_natDegree (p:=P)).trans_lt (by exact_mod_cast gt)) roots)
  have room : P.natDegree≤S.card := by omega
  have exactShape := exact_nodal_factor_of_same_degree room roots
  refine ⟨S,eqCard,?_,P,pNz,dP,exactShape,read⟩
  intro x inS
  obtain ⟨i,iR,_,ci⟩ := owner x inS
  by_cases origin : i=0
  · left
    rw [←ci,origin,minimum_strict_origin_clock_zero strict]
  · exact Or.inr (ci ▸ (actual_minimum_three_unit_lobatto_grid strict ho f6 last D F three).1 i iR origin)

#print axioms actual_minimum_h_times_quartic_annihilates
#print axioms actual_minimum_quiet_unit_quartic_profile

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
