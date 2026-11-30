module
public import ERK12WidthEighteenProtectedClosed
public import ERK12WidthEighteenNoSpillFibres
public import ERK12WidthEighteenGhostIngress

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint ERK11PaidPrefix
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem actual_noSpill_F6_terminal_zero
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b) {v : Fin 18→K} (pure : v∈zeroSpace A 6) :
    v (Fin.last 17)=0 := by
  have prot := actual_sharp_protected_successors_native ha ho f6
  obtain ⟨P,eq⟩ := actual_noSpill_pure_h_range ha ho f6 no pure
  have read := congrFun eq (Fin.last 17)
  rw [weightedEval_apply,prot.lastH,mul_zero,diag_apply] at read
  exact (mul_eq_zero.mp read.symm).resolve_left prot.lastLive

/-- Literal restoration of the ordinary constant payment at the true
unit-clock last stage. Any anchored original numerical grade-six
vector supported only at unit clock can be compensated there.
No transformed ordinary tableau is used. -/
theorem actual_sharp_compensate_unit_peer
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18→K} (grade : v∈treeSpace A 6) (anchor : v 0=0)
    (unitSupport : ∀ i,v i≠0 → nodes A i=1) :
    v-(row b v/b (Fin.last 17)) • coordinate (K:=K) (Fin.last 17)∈zeroSpace A 6 := by
  classical
  have prot := actual_sharp_protected_successors_native ha ho f6
  let t := Fin.last 17
  let k := row b v/b t
  let z := v-k • coordinate (K:=K) t
  change z∈zeroSpace A 6
  have zE : z∈treeSpace A 6 :=
    (treeSpace A 6).sub_mem grade ((treeSpace A 6).smul_mem k prot.lastAxis)
  have t0 : (0 : Fin 18)≠t := by decide
  have origin : z 0=0 := by simp [z,coordinate,t0,anchor]
  have bt : k*b t=row b v := div_mul_cancel₀ _ prot.lastLive
  have balance : row b z=0 := by
    simp only [z,map_sub,map_smul,row_coordinate,smul_eq_mul,bt,sub_self]
  apply origin_paid_probes_pure ha ho (q:=6) (by decide) (by decide) zE origin
  intro q _
  change (∑ i,(b i*(nodes A i)^q)*z i)=0
  have same : (∑ i,(b i*(nodes A i)^q)*z i)=row b z := by
    rw [row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases unit : nodes A i=1
    · rw [unit,one_pow,mul_one]
    · have vi : v i=0 := by by_contra nz; exact unit (unitSupport i nz)
      have notLast : i≠t := fun e=>unit (e ▸ prot.lastUnit)
      have zi : z i=0 := by simp [z,coordinate,notLast,vi]
      rw [zi,mul_zero,mul_zero]
  exact same.trans balance

/-- No nonzero ordinary read can lie in a late unit-clock grade-six
column avoiding the actual terminal if there is no living spill.
This handles the endpoint alternative independently of any
nonendpoint word or distinct-tail Newton obstruction. -/
theorem actual_noSpill_no_true_unit_peer
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b)
    {v : Fin 18→K} (grade : v∈treeSpace A 6) (anchor : v 0=0)
    (unitSupport : ∀ i,v i≠0 → nodes A i=1) (offLast : v (Fin.last 17)=0) :
    row b v=0 := by
  have prot := actual_sharp_protected_successors_native ha ho f6
  have pure := actual_sharp_compensate_unit_peer ha ho f6 grade anchor unitSupport
  have cut := actual_noSpill_F6_terminal_zero ha ho f6 no pure
  change (v-(row b v/b (Fin.last 17)) • coordinate (K:=K) (Fin.last 17)) (Fin.last 17)=0 at cut
  have cut0 : v (Fin.last 17)-row b v/b (Fin.last 17)=0 := by
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate,Pi.single_eq_same,mul_one] using cut
  rw [offLast,zero_sub,neg_eq_zero] at cut0
  exact (div_eq_zero_iff.mp cut0).resolve_right prot.lastLive

#print axioms actual_noSpill_F6_terminal_zero
#print axioms actual_sharp_compensate_unit_peer
#print axioms actual_noSpill_no_true_unit_peer

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
