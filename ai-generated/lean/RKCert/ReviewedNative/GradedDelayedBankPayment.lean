module

public import RKCert.ReviewedNative.GradedDelayedFiveBanks
public import RKCert.ReviewedNative.SDIRK8DualFivePaid
public import RKCert.ReviewedNative.GradedSignedVolterraRows

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed
open GradedPathHeight GradedPathHeight.Decorations GradedPathHeight.Wedges ShiftedWords RearRead
open scoped BigOperators Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {A : Matrix I I K} {b : I→K} {g : K}

theorem column_tree (w : List (Option K)) {v : I→K} {k : ℕ} (h : v∈treeSpace A k) :
    column (edgeMatrix A g) (nodes A) w v∈treeSpace A (k+w.length) := by
  induction w generalizing k v with
  | nil => exact h
  | cons p w ih =>
    rw [show k+(p::w).length=(k+1)+w.length by simp;omega]
    apply ih
    cases p with
    | none => simpa only [step,Words.fw,pow_one,FrontRead.hop,mat_apply] using FrontRead.hop_tree g h
    | some x =>
      rw [step,←act_mark]
      exact (treeSpace A (k+1)).sub_mem (diag_treeSpace A k h)
        ((treeSpace A (k+1)).smul_mem _ (treeSpace_mono A (Nat.le_succ k) h))

variable [CharZero K]

theorem column_pure (w : List (Option K)) {v : I→K} {k : ℕ} (h : v∈zeroSpace A k) :
    column (edgeMatrix A g) (nodes A) w v∈zeroSpace A (k+w.length) := by
  induction w generalizing k v with
  | nil => exact h
  | cons p w ih =>
    rw [show k+(p::w).length=(k+1)+w.length by simp;omega]
    apply ih
    cases p with
    | none =>
      rw [step,←act_hop]
      exact (zeroSpace A (k+1)).sub_mem (mat_zeroSpace_charZero A k h)
        ((zeroSpace A (k+1)).smul_mem _ (zeroSpace_mono A (Nat.le_succ k) h))
    | some x =>
      rw [step,←act_mark]
      exact (zeroSpace A (k+1)).sub_mem (diag_zeroSpace A k h)
        ((zeroSpace A (k+1)).smul_mem _ (zeroSpace_mono A (Nat.le_succ k) h))

theorem bank_pay (o : HasOrder 8 A b) (x y : K) :
    cleanTest A 4 (leftBank (edgeMatrix A g) (nodes A) b y) ∧
      rightBank (edgeMatrix A g) (nodes A) b x ∈ treeSpace A 3 := by
  let N:=edgeMatrix A g
  let c:=nodes A
  let a:=covector N c (from5 y) b
  let u:=covector N c run3 b
  let v:=column N c run4 1
  let w:=covector N c run4 b
  let e:=column N c (from2 x) 1
  let f:=column N c run3 1
  have lb : leftBank N c b y=(u ⬝ᵥ v) • a-(a ⬝ᵥ v) • u:=rfl
  have rb : rightBank N c b x=(w ⬝ᵥ f) • e-(w ⬝ᵥ e) • f:=rfl
  have word (op : List (Option K)) (size : op.length=3) : cleanTest A 4 (covector N c op b) := by
    intro t ht
    change covector N c op b ⬝ᵥ t=0
    rw [←adjunction]
    exact clean_seed o (by decide : 7+1≤8) _ (by simpa only [size] using column_pure (g:=g) op ht)
  have seed : (1:I→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  have col (op : List (Option K)) (size : op.length=3) : column N c op 1∈treeSpace A 3:=by
    simpa only [Nat.zero_add,size] using column_tree (g:=g) op seed
  refine ⟨?_,?_⟩
  · intro t ht
    change leftBank N c b y ⬝ᵥ t=0
    rw [lb,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    change _*row a t-_*row u t=0
    rw [word _ rfl t ht,word _ rfl t ht,mul_zero,mul_zero,sub_self]
  · change rightBank N c b x∈treeSpace A 3
    rw [rb]
    exact (treeSpace A 3).sub_mem ((treeSpace A 3).smul_mem _ (col _ rfl))
      ((treeSpace A 3).smul_mem _ (col _ rfl))

end RKResearch.Certified.Graded.IntegralWord.Delayed
