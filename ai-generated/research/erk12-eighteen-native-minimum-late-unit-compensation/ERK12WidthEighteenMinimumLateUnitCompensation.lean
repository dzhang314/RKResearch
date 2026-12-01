module
public import ERK12WidthEighteenMinimumThreeUnitAmplitude
public import ERK12WidthEighteenMinimumProtectedAligned
public import ERKNativeLiteralSixFourthTap

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11PaidPrefix ERK11BudgetFive Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def minimumUnitCompensate (b u v : Fin 18→K) (t : Fin 18) : Fin 18→K :=
  (b t*u t)•v-row (diag b u) v•coordinate t

/-- Clear the actual weighted unit line by a genuine terminal
coordinate correction. The construction is denominator-free;
its mass is reported in original dots. It neither rotates the
last six stages nor assumes reverse rooted order. -/
theorem actual_minimum_late_unit_compensation
    (ho : HasOrder 12 A b) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (P : MinimumProtectedAligned A b t)
    {u : Fin 18→K} (u5 : u∈zeroSpace A 5) (ut : u t≠0)
    {v : Fin 18→K} (late : LateAt 12 v)
    (unit : ∀ i,nodes A i≠1→v i=0) (hZero : row (quadraticSeed A b) v=0) :
    let T := minimumUnitCompensate b u v t
    T∈treeSpace A 6 ∧ LateAt 12 T ∧ (∀ i,nodes A i≠1→T i=0) ∧
      row b T=(b t*u t)*row b v-row (diag b u) v*b t := by
  dsimp only
  let g := diag b u
  let T := minimumUnitCompensate b u v t
  let y := reflectedClock A
  let h := quadraticSeed A b
  let L := (zeroSpace A 5).map (diag b)
  have gMem : g∈L := Submodule.mem_map_of_mem u5
  have gn : g≠0 := by
    intro z
    have e := congrFun z t
    change b t*u t=0 at e
    exact (mul_ne_zero last.live ut) e
  have lEq : K∙g=L := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr gMem)
    (by rw [finrank_span_singleton gn,show finrank K L=1 from F.weightedRank])
  have tLate : LateAt 12 (coordinate (K:=K) t) := by
    intro i hi
    have no : i≠t := by
      intro e
      change i.val < 12 at hi
      rw [e,P.lastPhysical] at hi
      exact (by decide : ¬(Fin.last 17).val < 12) hi
    simp [coordinate,no]
  have tUnit (i : Fin 18) (off : nodes A i≠1) : coordinate (K:=K) t i=0 := by
    have no : i≠t := fun e=>off (e.symm ▸ D.terminalUnit)
    simp [coordinate,no]
  have inE : T∈treeSpace A 6 := by
    rw [←annih_annih (treeSpace A 6),F.annihSplit]
    apply mem_annih.mpr
    intro z zIn
    obtain ⟨H,hBand,J,jLine,rfl⟩ := Submodule.mem_sup.mp zIn
    obtain ⟨Q,_,rfl⟩ := mem_weightedBand.mp hBand
    have qv : row (weightedEval y h Q) v=0 := by
      have proof : row (weightedEval y h Q) v=Q.eval 0*row h v := by
        simp only [row_apply,dotProduct,Finset.mul_sum,weightedEval_apply]
        apply Finset.sum_congr rfl
        intro i _
        by_cases u : nodes A i=1
        · have z : y i=0 := by change 1-nodes A i=0; rw [u,sub_self]
          rw [z,mul_assoc]
        · simp only [unit i u,mul_zero]
      rw [proof,show row h v=0 from hZero,mul_zero]
    have qt : weightedEval y h Q t=0 := by
      rw [weightedEval_apply,show h t=0 from D.hTerminalZero,mul_zero]
    have first : row (weightedEval y h Q) T=0 := by
      change row (weightedEval y h Q) ((b t*u t)•v-row g v•coordinate t)=0
      rw [map_sub,map_smul,map_smul,row_coordinate,qv,qt,smul_zero,smul_zero,sub_self]
    have lastRead : row g T=0 := by
      change row g ((b t*u t)•v-row g v•coordinate t)=0
      rw [map_sub,map_smul,map_smul,row_coordinate,show g t=b t*u t from rfl]
      simp only [smul_eq_mul,mul_comm,sub_self]
    change J∈L at jLine
    rw [←lEq] at jLine
    obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp jLine
    rw [row_apply,dotProduct_comm,←row_apply]
    rw [show row (weightedEval y h Q+x•g) T = row (weightedEval y h Q) T+x*row g T by
      simp [row_apply,add_dotProduct,smul_dotProduct]]
    rw [first,lastRead,mul_zero,add_zero]
  refine ⟨inE, (late.smul _).sub (tLate.smul _), ?_, ?_⟩
  · intro i off
    change (b t*u t)*v i-row g v*coordinate t i=0
    rw [unit i off,tUnit i off,mul_zero,mul_zero,sub_self]
  · change row b ((b t*u t)•v-row g v•coordinate t)=_
    rw [map_sub,map_smul,map_smul,row_coordinate,smul_eq_mul,smul_eq_mul]

#print axioms actual_minimum_late_unit_compensation

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
