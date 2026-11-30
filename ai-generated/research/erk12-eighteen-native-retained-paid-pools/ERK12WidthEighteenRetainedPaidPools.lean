module
public import ERK12WidthEighteenLiteralSuffixKernel
public import ERK12LatestPaidProjection

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Coordinatewise preservation of weighted values preserves every
weighted moment on the original clocks. -/
theorem clockMoment_of_weightProduct_eq {s : ℕ} {b c v w : Fin s→K}
    (same : diag b v=diag b w) (k : ℕ) :
    clockMoment b c v k=clockMoment b c w k := by
  simp only [clockMoment,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have eq : b i*v i=b i*w i := congrFun same i
  calc
    b i*(c i^k*v i) = (b i*v i)*c i^k := by ac_rfl
    _ = (b i*w i)*c i^k := congrArg (fun e=>e*c i^k) eq
    _ = b i*(c i^k*w i) := by ac_rfl

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}
variable [CharZero K]

/-- The exact five ordinary and three backward tests can be used on
a transported pure advance in *any* five possible retained original
positions, not just on the literal last five. The two true protected
physical rows must be among these possible positions. No ordinary
grade or order on the transported system is assumed. -/
theorem actual_sharp_retained_successor_pools
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v w : Fin 18→K} (pure : v∈zeroSpace A 6)
    (bKeep : diag b w=diag b (mat A v))
    (hKeep : ∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) w z=
                   clockCharge (quadraticSeed A b) (reflectedClock A) (mat A v) z)
    (T : Finset (Fin 18)) (size : T.card≤5) (support : ∀ i∉T,w i=0)
    (pen : penultimate18∈T) (last : Fin.last 17∈T) :
    (∀ z,clockCharge b (reflectedClock A) w z=0) ∧
      (∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) w z=0) := by
  classical
  have prot := actual_sharp_protected_successors_native ha ho f6
  obtain ⟨adv,_,mark⟩ := actual_sharp_paid_successor_probes ha ho f6 pure
  have distinct : reflectedClock A penultimate18≠reflectedClock A (Fin.last 17) := by
    intro eq
    apply prot.penOffUnit
    change (1:K)-nodes A penultimate18=1-nodes A (Fin.last 17) at eq
    rw [prot.lastUnit,sub_self] at eq
    exact (sub_eq_zero.mp eq).symm
  have ordinary (k : ℕ) (lt : k<5) : clockMoment b (reflectedClock A) w k=0 := by
    rw [clockMoment_of_weightProduct_eq bKeep,native_clockMoment ho
      (zeroSpace_le_treeSpace A 7 adv) (by omega)]
    have t := tap_zeroSpace ho (m:=k) (j:=7) (by omega) adv
    change tap A b k (mat A v)=0 at t
    rw [t,mul_zero]
  have backward (k : ℕ) (lt : k<3) :
      clockMoment (quadraticSeed A b) (reflectedClock A) w k=0 := by
    have sites : allPoolSites (quadraticSeed A b) (reflectedClock A) w=
        allPoolSites (quadraticSeed A b) (reflectedClock A) (mat A v) := by
      ext z
      rw [allPoolSites,allPoolSites,Finset.mem_filter,Finset.mem_filter,hKeep z]
    have scalar : clockMoment (quadraticSeed A b) (reflectedClock A) w k=
        clockMoment (quadraticSeed A b) (reflectedClock A) (mat A v) k := by
      rw [allPoolMoment_grouped _ _ w k,allPoolMoment_grouped _ _ (mat A v) k,sites]
      exact Finset.sum_congr rfl (fun z _=>by rw [hKeep z])
    rw [scalar,←sharp_h_mark_eq_clockMoment]
    exact mark ⟨k,lt⟩
  exact protected_paid_pools_zero _ _ _ _ T size support pen last
    prot.penLive prot.lastLive distinct ordinary backward

#print axioms clockMoment_of_weightProduct_eq
#print axioms actual_sharp_retained_successor_pools

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
