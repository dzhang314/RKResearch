module

public import PrefixRankAlgebra

@[expose] public section

namespace ERK11DonorSolve
open Lean.Grind ERK11PrefixRank
variable {K : Type} [CommRing K]

/-- The source circuit overwrites only cells strictly after the chosen
pivot column. Previously eliminated cells are left in its storage and
must not be reused as live coefficients. The final column is the RHS. -/
def rawStep (a : Nat→Nat→K) (k : Nat) (iv : K) (i j : Nat) : K :=
  if k<i ∧ k<j then a i j-(a i k*iv)*a k j else a i j

def masked (k : Nat) (a : Nat→Nat→K) (i j : Nat) : K :=
  if j<i ∧ j<k then 0 else a i j

theorem masked_rawStep (a : Nat→Nat→K) (k : Nat) (iv : K)
    (h : a k k*iv=1) : masked (k+1) (rawStep a k iv)=step (masked k a) k iv := by
  funext i j
  by_cases hi : i≤k
  · have hn : ¬ k<i := by omega
    by_cases hj : j<i ∧ j<k
    · have hJ : j<i ∧ j<k+1 := by omega
      simp only [masked,rawStep,step,if_pos hi,if_pos hJ,if_pos hj]
    · have hJ : ¬(j<i ∧ j<k+1) := by omega
      simp [masked,rawStep,step,hi,hn,hj,hJ]
  · have hI : k<i := by omega
    rcases Nat.lt_trichotomy j k with lo|eq|up
    · have hJ : j<i ∧ j<k+1 := by omega
      have hD : j<i ∧ j<k := by omega
      have hK : j<k ∧ j<k := ⟨lo,lo⟩
      simp [masked,rawStep,step,hi,hJ,hD,hK]
      grind
    · subst j
      have hm : k<i ∧ k<k+1 := by omega
      simp [masked,rawStep,step,hi,hm]
      grind
    · have hl : ¬(j<i ∧ j<k) := by omega
      have hg : ¬(j<i ∧ j<k+1) := by omega
      have hk : ¬(j<k ∧ j<k) := by omega
      simp [masked,rawStep,step,hi,hI,up,hl,hg,Nat.not_lt.mpr (Nat.le_of_lt up)]

def rawElim (a : Nat→Nat→K) (iv : Nat→K) : Nat→(Nat→Nat→K)
  | 0 => a
  | k+1 => rawStep (rawElim a iv k) k (iv k)

theorem masks_actual_elimination (a : Nat→Nat→K) (iv : Nat→K) (n : Nat)
    (h : ∀ k<n,rawElim a iv k k k*iv k=1) :
    masked n (rawElim a iv n)=eliminated a iv n := by
  induction n with
  | zero =>
    funext i j
    simp [rawElim,eliminated,masked]
  | succ k ih =>
    have hk : ∀ j<k,rawElim a iv j j j*iv j=1 := fun j hj=>h j (by omega)
    rw [rawElim,eliminated,masked_rawStep _ _ _ (h k (by omega)),ih hk]

def solves (n : Nat) (a : Nat→Nat→K) (z : Nat→K) : Prop :=
  ∀ i<n,sumN n (fun j=>a i j*z j)=a i n

/-- An inhomogeneous equation survives and reflects every true row
shear. In particular this step requires no positivity or pivot division. -/
theorem solved_after_step (n k : Nat) (hk : k<n) (v : K) (a : Nat→Nat→K)
    (z : Nat→K) :
    solves n (step a k v) z ↔ solves n a z := by
  constructor
  · intro hyp i hi
    have pivot := hyp k hk
    simp only [step,if_pos (Nat.le_refl k)] at pivot
    have he := hyp i hi
    by_cases h : i≤k
    · simpa only [step,if_pos h] using he
    · simp only [step,if_neg h] at he
      rw [elimination_reads,pivot] at he
      grind
  · intro hyp i hi
    by_cases h : i≤k
    · simpa only [step,if_pos h] using hyp i hi
    · simp only [step,if_neg h]
      rw [elimination_reads,hyp i hi,hyp k hk]

theorem solved_after_elimination (n : Nat) (a : Nat→Nat→K) (iv z : Nat→K)
    (m : Nat) (hm : m≤n) : solves n (eliminated a iv m) z ↔ solves n a z := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    exact (solved_after_step n m (by omega) (iv m) (eliminated a iv m) z).trans
      (ih (by omega))

def aboveRead (n : Nat) (a : Nat→Nat→K) (z : Nat→K) (i : Nat) : K :=
  sumN n (fun j=>if i<j then a i j*z j else 0)

private theorem sumN_add (n : Nat) (f g : Nat→K) :
    sumN n (fun j=>f j+g j)=sumN n f+sumN n g := by
  induction n with
  | zero=>simp only [sumN]; grind
  | succ n ih=>simp only [sumN,ih]; grind

private theorem sumN_congr (n : Nat) (f g : Nat→K)
    (h : ∀ j<n,f j=g j) : sumN n f=sumN n g := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumN,sumN,ih (fun j hj=>h j (by omega)),h n (by omega)]

theorem triangular_read (n : Nat) (a : Nat→Nat→K) (z : Nat→K)
    (h : below n n a) (i : Nat) (hi : i<n) :
    sumN n (fun j=>a i j*z j)=a i i*z i+aboveRead n a z i := by
  let f (j : Nat) := if j=i then a i j*z j else 0
  let g (j : Nat) := if i<j then a i j*z j else 0
  have t : sumN n (fun j=>a i j*z j)=sumN n (fun j=>f j+g j) := by
    apply sumN_congr
    intro j hj
    rcases Nat.lt_trichotomy j i with lo|eq|up
    · rw [h i hi j hj lo]
      simp [f,g,show j≠i by omega,show ¬(i<j) by omega] <;> grind
    · subst j
      simp [f,g] <;> grind
    · simp [f,g,up,show j≠i by omega] <;> grind
  rw [t,sumN_add,sumN_one n i f hi (fun j _ h=>by simp [f,h])]
  simp [f,g,aboveRead]

/-- Use the actual unswapped elimination tape and recorded reverse solve.
All row equations of the original augmented system are proved, despite
the source circuit's stale storage below its diagonal. -/
theorem literal_donor_solve (n : Nat) (a : Nat→Nat→K) (iv z : Nat→K)
    (pivots : ∀ i<n,rawElim a iv i i i*iv i=1)
    (back : ∀ i<n,z i=(rawElim a iv n i n-aboveRead n (rawElim a iv n) z i)*iv i) :
    solves n a z := by
  have hm (k : Nat) (hk:k≤n) : masked k (rawElim a iv k)=eliminated a iv k :=
    masks_actual_elimination a iv k (fun i hi=>pivots i (by omega))
  have hp (i : Nat) (hi:i<n) : eliminated a iv i i i*iv i=1 := by
    rw [←hm i (by omega)]
    simpa [masked] using pivots i hi
  let e := eliminated a iv n
  have low : below n n e := triangular n a iv hp n (Nat.le_refl n)
  apply (solved_after_elimination n a iv z n (Nat.le_refl n)).mp
  intro i hi
  change sumN n (fun j=>e i j*z j)=e i n
  rw [triangular_read n e z low i hi]
  have dia : e i i*iv i=1 := by
    unfold e
    rw [fixed_row _ _ i n i (by omega)]
    exact hp i hi
  have rhs : rawElim a iv n i n=e i n := by
    rw [show e=masked n (rawElim a iv n) from (hm n (Nat.le_refl n)).symm]
    simp [masked]
  have rest : aboveRead n (rawElim a iv n) z i=aboveRead n e z i := by
    rw [show e=masked n (rawElim a iv n) from (hm n (Nat.le_refl n)).symm]
    unfold aboveRead
    apply sumN_congr
    intro j _
    by_cases ht:i<j
    · have hn : ¬(j<i ∧ j<n) := by omega
      simp [ht,masked,hn]
    · simp [ht]
  have hb : z i=(e i n-aboveRead n e z i)*iv i := by simpa only [rhs,rest] using back i hi
  rw [hb]
  grind

#print axioms masked_rawStep
#print axioms literal_donor_solve
end ERK11DonorSolve
