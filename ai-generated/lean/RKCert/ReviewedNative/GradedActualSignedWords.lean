module

public import RKCert.ReviewedNative.GradedActualRowAnnihilator

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open Module FiniteRootedTree ShiftedWords
open scoped Matrix
variable {I K : Type*} [Fintype I] [Field K]

def adjAct (A : Matrix I I K) : Letter K→(I→K)→I→K
  | .hop g,v=>v ᵥ* A-g • v
  | .mark z,v=>diag (nodes A) v-z • v

def wordRow (A : Matrix I I K) (b : I→K) : List (Letter K) → I→K
  | []=>b
  | o::w=>adjAct A o (wordRow A b w)

theorem adjAct_pair (A : Matrix I I K) (o : Letter K) (v x : I→K) :
    row (adjAct A o v) x=row v (act A o x) := by
  cases o with
  | hop g =>
    change (v ᵥ* A-g • v) ⬝ᵥ x = v ⬝ᵥ (A *ᵥ x-g • x)
    rw [sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,Matrix.dotProduct_mulVec]
  | mark z =>
    change (diag (nodes A) v-z • v) ⬝ᵥ x=v ⬝ᵥ (diag (nodes A) x-z • x)
    rw [sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change nodes A i*v i*x i=v i*(nodes A i*x i)
    ac_rfl

theorem wordRow_pair (A : Matrix I I K) (b : I→K) (w : List (Letter K)) (x : I→K) :
    row (wordRow A b w) x=reading A b w x := by
  induction w generalizing x with
  | nil => rfl
  | cons o w ih =>
    change row (adjAct A o (wordRow A b w)) x=reading A b w (act A o x)
    rw [adjAct_pair,ih]

/-- Multiplication by a clock and transpose integration on a genuine
signed row each spend one *original rooted* grade. -/
theorem adjAct_silent {A : Matrix I I K} {v : I→K} {j : ℕ} (o : Letter K)
    (old : v∈silentRows A (j+1)) : adjAct A o v∈silentRows A j := by
  apply mem_silent.mpr
  intro x hx
  rw [adjAct_pair]
  apply mem_silent.mp old
  rcases o with g|z
  · exact (treeSpace A (j+1)).sub_mem (mat_treeSpace A j hx)
      ((treeSpace A (j+1)).smul_mem _ (treeSpace_mono A (Nat.le_succ _) hx))
  · exact (treeSpace A (j+1)).sub_mem (diag_treeSpace A j hx)
      ((treeSpace A (j+1)).smul_mem _ (treeSpace_mono A (Nat.le_succ _) hx))

/-- Form true signed linear combinations in reverse order, without
assuming the starting column consists of nonzero output weights. -/
def combination (A : Matrix I I K) (b : I→K) : List (K×List (Letter K))→I→K
  | []=>0
  | (a,w)::ws=>a • wordRow A b w+combination A b ws

def scalarCombo : List (K×List (Letter K))→ℕ→K
  | [],_=>0
  | (a,w)::ws,n=>a*model w n+scalarCombo ws n

variable [CharZero K]

theorem combo_rooted {A : Matrix I I K} {b : I→K} {p : ℕ} (o : HasOrder p A b)
    (t : FiniteRootedTree) (xs : List (K×List (Letter K)))
    (paid : ∀ u∈xs,(t.order:ℕ)+u.2.length≤p) :
    row (combination A b xs) (normTree A t)=scalarCombo xs (t.order:ℕ) := by
  induction xs with
  | nil => simp [combination,scalarCombo]
  | cons u xs ih =>
    obtain ⟨a,w⟩:=u
    change (a • wordRow A b w+combination A b xs) ⬝ᵥ normTree A t=_
    rw [add_dotProduct,smul_dotProduct]
    change a*row (wordRow A b w) (normTree A t)+row (combination A b xs) (normTree A t)=_
    rw [wordRow_pair,reading_normTree o w t (paid (a,w) (List.mem_cons_self ..)),
      ih (fun u m=>paid u (List.mem_cons_of_mem _ m))]
    rfl

theorem combo_silent {A : Matrix I I K} {b : I→K} {p j : ℕ} (o : HasOrder p A b)
    (xs : List (K×List (Letter K))) (jpaid : j+1≤p)
    (paid : ∀ u∈xs,j+1+u.2.length≤p)
    (test : ∀ n,0<n → n≤j+1 → scalarCombo xs n=0) : combination A b xs∈silentRows A j := by
  apply mem_silent_of_rooted o jpaid
  intro t ht
  rw [combo_rooted o t xs (fun u m=>by have h:=paid u m;omega)]
  exact test _ t.order.pos ht

end RKResearch.Certified.Graded.RearRead
