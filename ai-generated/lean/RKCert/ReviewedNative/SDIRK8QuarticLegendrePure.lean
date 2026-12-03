module

public import RKCert.ReviewedNative.GradedFiniteMidpointProbes
public import RKCert.ReviewedNative.NonsingularEightQuarticDefectRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.MidpointFour
open Module
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

def coeff (K : Type*) [Ring K] : Fin 5→K:=![1,-20,90,-140,70]
def gauss (x : K) := 1-20*x+90*x^2-140*x^3+70*x^4

omit [CharZero K] in
theorem at_clock {I : Type*} [Fintype I] (A : Matrix I I K) (i : I) :
    coeffEval A 4 (coeff K) i=gauss (nodes A i) := by
  rw [coeffEval_apply]
  simp only [normTree_clockTree,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  norm_num [Fin.sum_univ_succ,coeff,gauss]; ring

theorem gauss_pure (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (diag : ∀ i,A i i≠0) : (fun i=>gauss (nodes A i))∈zeroSpace A 4 := by
  have m:=nonsingular_rank_step o low diag 2 3 (by decide) (by decide)
  have n:=nonsingular_rank_step o low diag 4 1 (by decide) (by decide)
  have e : 4≤finrank K (treeSpace A 2):=parityCensus_le_finrank o low diag 2 (by decide)
  have cap : finrank K (treeSpace A 6)≤s:=by simpa only [finrank_fin_fun] using Submodule.finrank_le (treeSpace A 6)
  change 4+finrank K (treeSpace A 2)≤finrank K (treeSpace A 4) at m
  change 2+finrank K (treeSpace A 4)≤finrank K (treeSpace A 6) at n
  have ex:=exact_volterra_packet o low diag (j:=2) (q:=3) (by decide) (by decide)
    (show finrank K (treeSpace A 4)=4+finrank K (treeSpace A 2) by omega)
  rw [←show coeffEval A 4 (coeff K)=(fun i=>gauss (nodes A i)) from funext (at_clock A)]
  apply ex.zero_of_paid_probes o (by decide) (by decide) (coeffEval_mem_treeSpace A 4 _)
  intro i
  rw [probe_coeffEval o (by have h:=i.isLt;omega)]
  fin_cases i <;> norm_num [coeff,Fin.sum_univ_succ]

end RKResearch.Certified.Graded.MidpointFour
