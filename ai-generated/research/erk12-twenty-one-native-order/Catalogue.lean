module

public import SourceBudget

/-! Exact finite catalogues used only on the small head and word gates. -/

@[expose] public section
namespace ERK12Native.SourceBudget
noncomputable section

def treeList : (n : Nat) → List Tree
  | 0 => [.leaf]
  | n+1 => (List.finRange (n+1)).flatMap fun i =>
    (treeList i.val).flatMap fun a =>
      (treeList (n-i.val)).map (.join a)
termination_by n => n
decreasing_by all_goals omega

theorem mem_treeList (n : Nat) (t : Tree) :
    t ∈ treeList n ↔ t.size=n+1 := by
  revert t
  refine Nat.strongRecOn n ?_
  intro n ih t
  cases n with
  | zero =>
    rw [treeList]
    constructor
    · simp only [List.mem_singleton]
      rintro rfl
      rfl
    · intro h
      exact List.mem_singleton.mpr (leaf_of_size_one t h)
  | succ n =>
    rw [treeList,List.mem_flatMap]
    constructor
    · rintro ⟨i, -, hm⟩
      have hi := i.isLt
      obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      have A := (ih i.val i.isLt a).mp ha
      have B := (ih (n-i.val) (by omega) b).mp hb
      simp only [size_join]
      have hi := i.isLt
      omega
    · intro h
      cases t with
      | leaf => simp at h
      | join a b =>
        have pa := size_pos a
        have pb := size_pos b
        simp only [size_join] at h
        let i : Fin (n+1) := ⟨a.size-1,by omega⟩
        have hi := i.isLt
        refine ⟨i,List.mem_finRange i,List.mem_flatMap.mpr ⟨a,?_,?_⟩⟩
        · apply (ih i.val i.isLt a).mpr
          dsimp [i]
          omega
        · refine List.mem_map.mpr ⟨b,?_,rfl⟩
          apply (ih (n-i.val) (by omega) b).mpr
          dsimp [i]
          omega

/-- A computationally reducible bounded implementation of the same catalogue. -/
def execTrees : Nat → Nat → List Tree
  | 0,_ => []
  | _+1,0 => [.leaf]
  | f+1,n+1 => (List.finRange (n+1)).flatMap fun i =>
    (execTrees f i.val).flatMap fun a =>
      (execTrees f (n-i.val)).map (.join a)

theorem exec_eq_treeList (f n : Nat) (h : n<f) : execTrees f n=treeList n := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => simp [execTrees, treeList]
    | succ n =>
      rw [execTrees,treeList]
      congr 1
      funext i
      have hi := i.isLt
      rw [ih i.val (by omega),ih (n-i.val) (by omega)]

theorem mem_execTrees (f n : Nat) (h : n<f) (t : Tree) :
    t ∈ execTrees f n ↔ t.size=n+1 := by
  rw [exec_eq_treeList f n h,mem_treeList]

def wordList : (n : Nat) → List Word
  | 0 => [[]]
  | n+1 => (wordList n).map (false::·) ++ (wordList n).map (true::·)

theorem mem_wordList (n : Nat) (w : Word) :
    w ∈ wordList n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [wordList]
  | succ n ih =>
    cases w with
    | nil => simp [wordList]
    | cons b w =>
      cases b <;> simp [wordList, ih]

def forestNat : Tree → Nat
  | .leaf => 1
  | .join a b => forestNat a*(b.size*forestNat b)

theorem forest_pos (t : Tree) : 0<forestNat t := by
  induction t with
  | leaf => decide
  | join a b ha hb =>
    exact Nat.mul_pos ha (Nat.mul_pos (size_pos b) hb)

end
end ERK12Native.SourceBudget

#print axioms ERK12Native.SourceBudget.mem_treeList
#print axioms ERK12Native.SourceBudget.mem_wordList
