module

public import RKCert.ReviewedNative.SDIRK8SignedQuadraticTransfer
public import RKCert.ReviewedNative.GradedForwardQuarticColumn

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open GradedPathHeight.Words ShiftedWords CubicReads
open scoped BigOperators Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
variable {A : Matrix I I K} {b : I→K}

omit [CharZero K] in
theorem three_hops_mem (A : Matrix I I K) (g : K) :
    fw (edgeMatrix A g) 3 1∈treeSpace A 3 := by
  have unit : (1:I→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  have hp:=FrontRead.hop_tree g (FrontRead.hop_tree g (FrontRead.hop_tree g unit))
  have eq : fw (edgeMatrix A g) 1 (fw (edgeMatrix A g) 1 (fw (edgeMatrix A g) 1 (1:I→K)))=
      fw (edgeMatrix A g) 3 1:=by rw [fw_fw,fw_fw]
  rw [←eq]
  simpa only [fw,pow_one,FrontRead.hop,mat_apply] using hp

omit [DecidableEq I] [CharZero K] in
theorem reflected_power_mem (A : Matrix I I K) {v : I→K} {j : ℕ} (hv : v∈treeSpace A j) (k : ℕ) :
    (fun i=>(1-nodes A i)^k*v i)∈treeSpace A (j+k) := by
  induction k with
  | zero => simpa only [Nat.add_zero,pow_zero,one_mul] using hv
  | succ k ih =>
    have z:=(treeSpace A (j+k+1)).sub_mem (treeSpace_mono A (Nat.le_succ _) ih) (diag_treeSpace A _ ih)
    convert z using 1
    funext i
    change (1-nodes A i)^(k+1)*v i=(1-nodes A i)^k*v i-nodes A i*((1-nodes A i)^k*v i)
    rw [pow_succ]
    ring

/-- Ascending powers of 1−c can be read against the actual signed
quadratic and original N³1, without dividing by any b coordinate. -/
theorem actual_dual_linear (o : HasOrder 8 A b) (g : K) {q : I→K}
    (norm : ∀ i,b i*q i=signedSecond A b i) {k : ℕ} (hk : k≤2) :
    (fun i=>b i*q i*(1-nodes A i)^k) ⬝ᵥ fw (edgeMatrix A g) 3 1=0 := by
  have paid : signedSecond A b∈silentRows A 5:=by rw [←second_combo];exact (term_membership o).2.1
  have hv:=reflected_power_mem A (three_hops_mem A g) k
  have z:=mem_silent.mp paid _ (treeSpace_mono A (by omega : 3+k≤5) hv)
  change (∑ i,(b i*q i*(1-nodes A i)^k)*_)=0
  simp only [norm,mul_assoc]
  exact z

omit [CharZero K] in
/-- This square uses the grade-four *ordinary* pure column q², times
the original N³1. There is no positivity or signed square hypothesis. -/
theorem actual_dual_square (o : HasOrder 8 A b) (g : K) {q : I→K} (pure : q∈zeroSpace A 2) :
    (fun i=>b i*(q i)^2) ⬝ᵥ fw (edgeMatrix A g) 3 1=0 := by
  have paid:=weighted_silent o (by decide : 4+3+1≤8) (zeroSpace_mul pure pure)
  have z:=mem_silent.mp paid _ (three_hops_mem A g)
  simpa only [row_apply,pow_two,Pi.mul_apply] using z

end RKResearch.Certified.Graded.RearRead
