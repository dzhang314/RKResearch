module
public import ERK12BetaElevenMidpoint
public import ERK12BetaWeightedWords

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Module Reverse FiniteRootedTree ERK11PaidPrefix
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {s m r : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

theorem beta_tap_coeffEval_degree (ho : HasBetaOrder m r A b) (k q : ℕ) (pay : k+q+1≤r)
    (a : Fin (q+1)→K) :
    tap A b k (coeffEval A q a)=∑ j : Fin (q+1), a j*betaValue K (m+k) (j.val+1) := by
  rw [coeffEval_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,beta_tap_normTree ho k _ (by rw [order_clockTree];have :=j.isLt;omega),
    order_clockTree]

private theorem beta_coeffEval_prefix (ha : ∀ i j,i≤j→A i j=0)
    (hk : 10≤s+1) (a : Fin 6→K) :
    prefixRestrict hk (coeffEval A 5 a)=coeffEval (prefixMatrix A hk) 5 a := by
  simp only [coeffEval_apply,map_sum,map_smul,normTree_prefix ha hk]

/-- Factoring all five positive taps through the literal first ten
rows would give genuine separation on that prefix. Only the paid
shift-one order and the actual prefix are used. -/
theorem beta_one_prefixSeparated_of_all_taps_kill_late
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (hk : 10≤s+1)
    (kill : ∀ v∈treeSpace A 5, prefixRestrict hk v=0 →
      ∀ k : Fin 5,tap A b (k.val+1) v=0) :
    ∀ a,coeffEval (prefixMatrix A hk) 5 a∈zeroSpace (prefixMatrix A hk) 5 → a=0 := by
  intro a ev
  have z : a 0=0 := (coeffEval_origin (prefix_strict_lower ha hk) 5 a).symm.trans
    (origin_zeroSpace (prefix_strict_lower ha hk) 5 ev)
  rw [←zeroSpace_prefix ha hk 5] at ev
  obtain ⟨d,hd,ed⟩ := ev
  let v := coeffEval A 5 a-d
  have vm : v∈treeSpace A 5 := (treeSpace A 5).sub_mem (coeffEval_mem_treeSpace A 5 a)
    (zeroSpace_le_treeSpace A 5 hd)
  have pv : prefixRestrict hk v=0 := by
    change prefixRestrict hk (coeffEval A 5 a-d)=0
    rw [map_sub,beta_coeffEval_prefix ha hk,ed,sub_self]
  have shifts (k : ℕ) (kl : k≤4) :
      ∑ j : Fin 5,a j.succ*betaValue K (2+k) (j.val+2)=0 := by
    have p : k+1+5+1≤r := by omega
    have e := kill v vm pv ⟨k,by omega⟩
    change tap A b (k+1) (coeffEval A 5 a-d)=0 at e
    rw [map_sub,beta_tap_zeroSpace ho (k:=k+1) (j:=5) p hd,sub_zero,
      beta_tap_coeffEval_degree ho (k+1) 5 p,Fin.sum_univ_succ,z,zero_mul,zero_add] at e
    simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  have h (i : Fin 5) : ∑ j : Fin 5,a j.succ*betaFiveGram K 1 i j=0 := by
    have e := beta_shift_tests_imply_clock (fun j : Fin 5=>a j.succ) (fun j=>j.val+2)
      (fun _=>by omega) 2 i.val (fun k ki=>shifts k (by have :=i.isLt;omega))
    simpa only [betaFiveGram,Fin.val_one,Nat.reduceAdd,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  ext i
  exact Fin.cases z (congrFun (betaFiveGram_kernel 1 (fun j=>a j.succ) h)) i

private theorem beta_ten_no_separation (B : Matrix (Fin 10) (Fin 10) K)
    (ha : ∀ i j,i≤j→B i j=0)
    (sep : ∀ a,coeffEval B 5 a∈zeroSpace B 5 → a=0) : False := by
  have p := grade_five_surplus ha (PolySeparated.of_coeff sep)
  have rank : finrank K (treeSpace B 5) = 6+finrank K (zeroSpace B 5) := by
    rw [characteristic_zero_treeSpace]
    exact rank_coeff_sup_of_separated (zeroSpace B 5) sep
  have upper := Submodule.finrank_le (treeSpace B 5)
  rw [Module.finrank_fin_fun K,rank] at upper
  omega

/-- At least one real grade-five column vanishing on the first ten
rows has a nonzero genuine positive tap. This finishes the autonomous
weighted early-prefix decoder step, but not the penultimate or the
later physical detector argument. -/
theorem beta_one_eleven_earns_positive_late_tap
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (hk : 10≤s+1) :
    ∃ v∈treeSpace A 5,prefixRestrict hk v=0 ∧ ∃ k : Fin 5,tap A b (k.val+1) v≠0 := by
  classical
  by_contra no
  have kill (v : Fin (s+1)→K) (hv : v∈treeSpace A 5) (late : prefixRestrict hk v=0)
      (k : Fin 5) : tap A b (k.val+1) v=0 := by
    by_contra visible
    exact no ⟨v,hv,late,⟨k,visible⟩⟩
  exact beta_ten_no_separation (prefixMatrix A hk) (prefix_strict_lower ha hk)
    (beta_one_prefixSeparated_of_all_taps_kill_late ha ho paid hk kill)

#print axioms beta_tap_coeffEval_degree
#print axioms beta_one_prefixSeparated_of_all_taps_kill_late
#print axioms beta_one_eleven_earns_positive_late_tap

end
end RKResearch.Certified.Graded.WeightedNative
end
