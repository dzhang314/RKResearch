module

public import RKCert.ReviewedNative.GradedSignedShiftOperators

@[expose] public section
/-! The transpose of the genuine Volterra commutator carries paid
signed words into the actual original row annihilator. -/
namespace RKResearch.Certified.Graded.RearRead
open scoped Matrix
variable {I K : Type*} [Fintype I] [Field K]

def reverseVolterra (A : Matrix I I K) : (I→K)→ₗ[K](I→K) :=
  let T:=reverseStep A 0
  let Y:=reverseMark A 0
  Y.comp T - T.comp Y - T.comp T

theorem revStep_pair (A : Matrix I I K) (g : K) (v x : I→K) :
    row (reverseStep A g v) x=row v (mat A x-g • x) :=
  (congrArg (fun u=>row u x) (adj_hop A g v)).symm.trans (adjAct_pair A (.hop g) v x)

theorem revMark_pair (A : Matrix I I K) (g : K) (v x : I→K) :
    row (reverseMark A g v) x=row v (reverseMark A g x) := by
  apply Finset.sum_congr rfl
  intro i _
  change (1-g-nodes A i)*v i*x i=v i*((1-g-nodes A i)*x i)
  ring

theorem revMark_split (A : Matrix I I K) (g : K) (x : I→K) :
    reverseMark A g x=(1-g) • x - diag (nodes A) x := by
  funext i
  change (1-g-nodes A i)*x i=(1-g)*x i-nodes A i*x i
  ring

theorem revVolterra_pair (A : Matrix I I K) (v x : I→K) :
    row (reverseVolterra A v) x=row v (volterra A x) := by
  let T:=reverseStep A 0
  let Y:=reverseMark A 0
  change (Y (T v)-T (Y v)-T (T v)) ⬝ᵥ x=_
  rw [sub_dotProduct,sub_dotProduct]
  change row (reverseMark A 0 (reverseStep A 0 v)) x-
    row (reverseStep A 0 (reverseMark A 0 v)) x-row (reverseStep A 0 (reverseStep A 0 v)) x=_
  simp only [revMark_pair,revStep_pair,zero_smul,sub_zero]
  simp only [revMark_split,sub_zero,one_smul,volterra,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
  abel

def cleanTest (A : Matrix I I K) (j : ℕ) (v : I→K) :=
  ∀ x∈zeroSpace A j,row v x=0

theorem cleanTest_mono {A : Matrix I I K} {j k : ℕ} (le : j≤k) {v : I→K}
    (old : cleanTest A k v) : cleanTest A j v :=
  fun x hx=>old x (zeroSpace_mono A le hx)

theorem clean_seed {A : Matrix I I K} {b : I→K} {p j : ℕ} (o : HasOrder p A b)
    (pay : j+1≤p) : cleanTest A j b := by
  intro x hx
  have z:=probe_zeroSpace (k:=0) o (by omega) hx
  change probe A b 0 x=0 at z
  simpa only [probe,pow_zero,mul_one] using z

theorem clean_step [CharZero K] {A : Matrix I I K} {j : ℕ} {v : I→K}
    (g : K) (old : cleanTest A (j+1) v) : cleanTest A j (reverseStep A g v) := by
  intro x hx
  rw [revStep_pair]
  exact old _ ((zeroSpace A (j+1)).sub_mem (mat_zeroSpace_charZero A j hx)
    ((zeroSpace A (j+1)).smul_mem _ (zeroSpace_mono A (Nat.le_succ j) hx)))

theorem clean_mark {A : Matrix I I K} {j : ℕ} {v : I→K}
    (g : K) (old : cleanTest A (j+1) v) : cleanTest A j (reverseMark A g v) := by
  intro x hx
  rw [revMark_pair,revMark_split]
  exact old _ ((zeroSpace A (j+1)).sub_mem
    ((zeroSpace A (j+1)).smul_mem _ (zeroSpace_mono A (Nat.le_succ j) hx))
    (diag_zeroSpace A j hx))

theorem clean_volterra {A : Matrix I I K} {b v : I→K} {p j : ℕ} (o : HasOrder p A b)
    (pay : j+2≤p) (old : cleanTest A (j+2) v) : reverseVolterra A v∈silentRows A j := by
  apply mem_silent.mpr
  intro x hx
  rw [revVolterra_pair]
  exact old _ (volterra_treeSpace o j pay hx)

end RKResearch.Certified.Graded.RearRead
