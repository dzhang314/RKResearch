module

public import Init

/-! Strict rooted-word pruning after an arbitrary paid grade. This is the
same unit/graft/root-product grammar as the revive-ghost receipt. The
minimal scalar identities are explicit, so it builds with stock Init and
does not assume a characteristic-zero field or division. -/

@[expose] public section
namespace RKResearch.ERKLateDuplicatePruning

universe u
set_option linter.unusedSectionVars false
variable {K : Type u} [Zero K] [One K] [Add K] [Sub K] [Mul K]

structure ScalarLaws (K : Type u) [Zero K] [One K] [Add K] [Sub K] [Mul K] where
  addZero : ∀ x : K, x + 0 = x
  zeroAdd : ∀ x : K, 0 + x = x
  mulZero : ∀ x : K, x * 0 = 0
  zeroMul : ∀ x : K, 0 * x = 0
  mulOne : ∀ x : K, x * 1 = x
  oneMul : ∀ x : K, 1 * x = x
  addReverseSub : ∀ x y : K, x + (y-x) = y

abbrev Vec (K : Type u) (n : Nat) := Fin n → K
variable {n : Nat}

def add (x y : Vec K n) : Vec K n := fun k => x k + y k
def scale (a : K) (x : Vec K n) : Vec K n := fun k => a * x k
def prod (x y : Vec K n) : Vec K n := fun k => x k * y k
def unitVec : Vec K n := fun _ => 1
def basis (j : Fin n) : Vec K n := fun k => if k=j then 1 else 0

def LinearStage (A : Vec K n → Vec K n) : Prop :=
  (∀ x y, A (add x y) = add (A x) (A y)) ∧
  (∀ a x, A (scale a x) = scale a (A x))

def LinearOutput (b : Vec K n → K) : Prop :=
  (∀ x y, b (add x y) = b x + b y) ∧
  (∀ a x, b (scale a x) = a * b x)

def Strict (A : Vec K n → Vec K n) : Prop :=
  ∀ i x y, (∀ j : Fin n, j.val < i.val → x j = y j) → A x i = A y i

def redirect (i j : Fin n) (x : Vec K n) : Vec K n :=
  fun k => if k=j then x i else x k

def patch (i j : Fin n) (A : Vec K n → Vec K n) : Vec K n → Vec K n :=
  fun x => A (redirect i j x)

theorem redirectAdd (laws : ScalarLaws K) (i j : Fin n) (x : Vec K n) :
    redirect i j x = add x (scale (x i - x j) (basis j)) := by
  funext k
  by_cases hk : k=j
  · subst k
    simpa [redirect,add,scale,basis,laws.mulOne] using
      (laws.addReverseSub (x j) (x i)).symm
  · simp [redirect, add, scale, basis, hk, laws.mulZero, laws.addZero]

theorem redirectFixed (i j : Fin n) (x : Vec K n) (h : x i = x j) :
    redirect i j x = x := by
  funext k
  by_cases hk : k=j
  · subst k
    simp [redirect,h]
  · simp [redirect,hk]

theorem redirectLinear (i j : Fin n) : LinearStage (redirect i j : Vec K n → Vec K n) := by
  constructor
  · intro x y
    funext k
    by_cases hk : k=j <;> simp [redirect,add,hk]
  · intro a x
    funext k
    by_cases hk : k=j <;> simp [redirect,scale,hk]

theorem patchLinear (i j : Fin n) (A : Vec K n → Vec K n) (ha : LinearStage A) :
    LinearStage (patch i j A) := by
  constructor
  · intro x y
    simp only [patch,(redirectLinear i j).1,ha.1]
  · intro a x
    simp only [patch,(redirectLinear i j).2,ha.2]

theorem strictPatch (i j : Fin n) (ordered : i.val < j.val)
    (A : Vec K n → Vec K n) (ha : Strict A) :
    Strict (patch i j A) := by
  intro k x y hpre
  apply ha
  intro l hl
  by_cases he : l=j
  · subst l
    simp [redirect,hpre i (Nat.lt_trans ordered hl)]
  · simp [redirect,he,hpre l hl]

/-- The redirected operator no longer reads the discarded donor coordinate. -/
theorem patchColumnZero (laws : ScalarLaws K) (i j : Fin n) (diff : i ≠ j)
    (A : Vec K n → Vec K n) (ha : LinearStage A) :
    patch i j A (basis j) = (fun _ => 0) := by
  have hzero : redirect i j (basis j : Vec K n) = scale (0 : K) (basis j) := by
    funext k
    by_cases hk : k=j
    · subst k
      simp [redirect,basis,diff,scale,laws.zeroMul]
    · simp [redirect,basis,hk,scale,laws.zeroMul]
  simp only [patch,hzero,ha.2]
  funext k
  exact laws.zeroMul _

inductive Word where
  | unit : Word
  | advance : Word → Word
  | mul : Word → Word → Word

def grade : Word → Nat
  | .unit => 0
  | .advance t => grade t + 1
  | .mul t u => grade t + grade u

def eval (A : Vec K n → Vec K n) : Word → Vec K n
  | .unit => unitVec
  | .advance t => A (eval A t)
  | .mul t u => prod (eval A t) (eval A u)

theorem gradeZero (laws : ScalarLaws K) (A : Vec K n → Vec K n)
    (t : Word) (h : grade t = 0) : eval A t = unitVec := by
  induction t with
  | unit => rfl
  | advance t ih => simp [grade] at h
  | mul t u it iu =>
    have ht : grade t=0 := by simp [grade] at h; omega
    have hu : grade u=0 := by simp [grade] at h; omega
    simp only [eval,it ht,iu hu]
    funext k
    exact laws.oneMul 1

/-- Redirecting a donor to a matched earlier row preserves the full numerical
profile through one grade beyond the asserted agreement. -/
theorem patchEval (i j : Fin n) (A : Vec K n → Vec K n)
    (m : Nat) (agree : ∀ t, grade t ≤ m → eval A t i = eval A t j)
    (t : Word) (ht : grade t ≤ m+1) : eval (patch i j A) t = eval A t := by
  induction t with
  | unit => rfl
  | advance t ih =>
    have ht0 : grade t ≤ m := by simp [grade] at ht; omega
    have ht1 : grade t ≤ m+1 := by omega
    simp only [eval,ih ht1,patch,redirectFixed i j _ (agree t ht0)]
  | mul t u it iu =>
    have ht0 : grade t ≤ m+1 := by simp [grade] at ht; omega
    have hu0 : grade u ≤ m+1 := by simp [grade] at ht; omega
    simp only [eval,it ht0,iu hu0]

/-- The second additional grade is safe for output when the original
advanced late axis is killed by the output functional. -/
theorem patchRead (laws : ScalarLaws K) (i j : Fin n)
    (A : Vec K n → Vec K n) (b : Vec K n → K)
    (ha : LinearStage A) (hb : LinearOutput b) (col : b (A (basis j))=0)
    (m : Nat) (agree : ∀ t, grade t ≤ m → eval A t i = eval A t j)
    (t : Word) (ht : grade t ≤ m+2) :
    b (eval (patch i j A) t) = b (eval A t) := by
  induction t with
  | unit => rfl
  | advance t ih =>
    have ht1 : grade t ≤ m+1 := by simp [grade] at ht; omega
    simp only [eval,patchEval i j A m agree t ht1,patch,redirectAdd laws i j,
      ha.1,ha.2,hb.1,hb.2,col,laws.mulZero,laws.addZero]
  | mul t u it iu =>
    by_cases ht0 : grade t=0
    · have hu : grade u ≤ m+2 := by simp [grade] at ht; omega
      simp only [eval,gradeZero laws _ t ht0]
      have e (v : Vec K n) : prod unitVec v = v := by
        funext k
        exact laws.oneMul (v k)
      rw [e,e]
      exact iu hu
    · by_cases hu0 : grade u=0
      · have hs : grade t ≤ m+2 := by simp [grade] at ht; omega
        simp only [eval,gradeZero laws _ u hu0]
        have e (v : Vec K n) : prod v unitVec = v := by
          funext k
          exact laws.mulOne (v k)
        rw [e,e]
        exact it hs
      · have hs : grade t ≤ m+1 := by simp [grade] at ht; omega
        have hu : grade u ≤ m+1 := by simp [grade] at ht; omega
        simp only [eval,patchEval i j A m agree t hs,patchEval i j A m agree u hu]

/-- Ordered embedding omitting the single late coordinate j. -/
def skip (j : Fin (n+1)) (a : Fin n) : Fin (n+1) :=
  if h : a.val < j.val then ⟨a.val,by omega⟩ else ⟨a.val+1,by omega⟩

theorem skipNe (j : Fin (n+1)) (a : Fin n) : skip j a ≠ j := by
  intro h
  have hv : (skip j a).val = j.val := congrArg Fin.val h
  unfold skip at hv
  split at hv <;> simp_all <;> omega

theorem skipLt (j : Fin (n+1)) (a b : Fin n) :
    (skip j a).val < (skip j b).val ↔ a.val < b.val := by
  unfold skip
  split <;> split <;> simp_all <;> omega

def unskip (j k : Fin (n+1)) (hk : k ≠ j) : Fin n :=
  if h : k.val < j.val then ⟨k.val,by omega⟩
  else ⟨k.val-1, by
    have kv : k.val ≠ j.val := fun e => hk (Fin.ext e)
    omega⟩

theorem skipUnskip (j k : Fin (n+1)) (hk : k ≠ j) :
    skip j (unskip j k hk) = k := by
  apply Fin.ext
  have kv : k.val ≠ j.val := fun e => hk (Fin.ext e)
  by_cases h : k.val < j.val
  · simp [unskip,skip,h]
  · have h' : ¬ k.val-1 < j.val := by omega
    simp [unskip,skip,h,h']
    omega

theorem unskipSkip (j : Fin (n+1)) (a : Fin n) :
    unskip j (skip j a) (skipNe j a) = a := by
  apply Fin.ext
  by_cases h : a.val < j.val
  · simp [unskip,skip,h]
  · have h' : ¬ a.val+1 < j.val := by omega
    simp [unskip,skip,h,h']

def trim (j : Fin (n+1)) (x : Vec K (n+1)) : Vec K n :=
  fun a => x (skip j a)

def pad (j : Fin (n+1)) (x : Vec K n) : Vec K (n+1) :=
  fun k => if hk : k = j then 0 else x (unskip j k hk)

theorem padTrimAt (j k : Fin (n+1)) (hk : k ≠ j) (x : Vec K (n+1)) :
    pad j (trim j x) k = x k := by
  simp [pad,trim,hk,skipUnskip]

theorem padTrimAdd (laws : ScalarLaws K) (j : Fin (n+1)) (x : Vec K (n+1)) :
    pad j (trim j x) = add x (scale (0 - x j) (basis j)) := by
  funext k
  by_cases hk : k=j
  · subst k
    simpa [pad,add,scale,basis,laws.mulOne] using
      (laws.addReverseSub (x j) 0).symm
  · rw [padTrimAt j k hk]
    simp [add,scale,basis,hk,laws.mulZero,laws.addZero]

theorem patchPadTrim (i j : Fin (n+1)) (diff : i ≠ j)
    (A : Vec K (n+1) → Vec K (n+1)) (x : Vec K (n+1)) :
    patch i j A (pad j (trim j x)) = patch i j A x := by
  apply congrArg A
  funext k
  by_cases hk : k=j
  · subst k
    simpa [redirect] using padTrimAt j i diff x
  · simpa [redirect,hk] using padTrimAt j k hk x

def removeStage (i j : Fin (n+1)) (A : Vec K (n+1) → Vec K (n+1)) :
    Vec K n → Vec K n :=
  fun x => trim j (patch i j A (pad j x))

def removeOutput (j : Fin (n+1)) (b : Vec K (n+1) → K) : Vec K n → K :=
  fun x => b (pad j x)

/-- Every retained output coefficient is literally unchanged. -/
theorem retainedWeight (j : Fin (n+1)) (a : Fin n)
    (b : Vec K (n+1) → K) :
    removeOutput j b (basis a) = b (basis (skip j a)) := by
  apply congrArg b
  funext k
  by_cases hk : k=j
  · subst k
    have gj : j ≠ skip j a := Ne.symm (skipNe j a)
    simp [pad,basis,gj]
  · have e : unskip j k hk = a ↔ k = skip j a := by
      constructor
      · intro h
        rw [← h,skipUnskip]
      · intro h
        subst k
        exact unskipSkip j a
    simp [pad,basis,hk,e]

theorem padLinear (laws : ScalarLaws K) (j : Fin (n+1)) :
    (∀ x y : Vec K n, pad j (add x y) = add (pad j x) (pad j y)) ∧
    (∀ (a : K) (x : Vec K n), pad j (scale a x) = scale a (pad j x)) := by
  constructor
  · intro x y
    funext k
    by_cases hk : k=j <;> simp [pad,add,hk,laws.zeroAdd]
  · intro a x
    funext k
    by_cases hk : k=j <;> simp [pad,scale,hk,laws.mulZero]

theorem removeLinear (laws : ScalarLaws K) (i j : Fin (n+1))
    (A : Vec K (n+1) → Vec K (n+1)) (ha : LinearStage A) :
    LinearStage (removeStage i j A) := by
  constructor
  · intro x y
    simp only [removeStage, (padLinear laws j).1, (patchLinear i j A ha).1]
    rfl
  · intro a x
    simp only [removeStage, (padLinear laws j).2, (patchLinear i j A ha).2]
    rfl

theorem removeOutputLinear (laws : ScalarLaws K) (j : Fin (n+1))
    (b : Vec K (n+1) → K) (hb : LinearOutput b) :
    LinearOutput (removeOutput j b) := by
  constructor
  · intro x y
    simp only [removeOutput,(padLinear laws j).1,hb.1]
  · intro a x
    simp only [removeOutput,(padLinear laws j).2,hb.2]

theorem removeStrict (i j : Fin (n+1)) (ordered : i.val < j.val)
    (A : Vec K (n+1) → Vec K (n+1)) (ha : Strict A) :
    Strict (removeStage i j A) := by
  intro a x y h
  apply strictPatch i j ordered A ha
  intro k hk
  by_cases hkj : k=j
  · simp [pad,hkj]
  · have hh : (unskip j k hkj).val < a.val := by
      apply (skipLt j (unskip j k hkj) a).mp
      rw [skipUnskip]
      exact hk
    simp [pad,hkj,h _ hh]

theorem removeEval (i j : Fin (n+1)) (diff : i ≠ j)
    (A : Vec K (n+1) → Vec K (n+1)) (t : Word) :
    eval (removeStage i j A) t = trim j (eval (patch i j A) t) := by
  induction t with
  | unit => rfl
  | advance t ih => simp only [eval,removeStage,ih,patchPadTrim i j diff A]
  | mul t u it iu =>
    simp only [eval,it,iu]
    rfl

theorem removeRead (laws : ScalarLaws K) (i j : Fin (n+1))
    (ordered : i.val < j.val) (A : Vec K (n+1) → Vec K (n+1))
    (b : Vec K (n+1) → K) (ha : LinearStage A) (hb : LinearOutput b)
    (ghost : b (basis j)=0) (col : b (A (basis j))=0)
    (m : Nat) (agree : ∀ t, grade t ≤ m → eval A t i = eval A t j)
    (t : Word) (ht : grade t ≤ m+2) :
    removeOutput j b (eval (removeStage i j A) t) = b (eval A t) := by
  have diff : i ≠ j := by intro e; subst i; omega
  rw [removeEval i j diff A t]
  simp only [removeOutput, padTrimAdd laws j, hb.1,hb.2,ghost,
    laws.mulZero,laws.addZero]
  exact patchRead laws i j A b ha hb col m agree t ht

/-- Actual one-stage decrease on Fin indices. At m=7 it preserves every
rooted-word output through grade 9 (classical rooted order 10), including at
grade 9 an outer unary graft on a grade-8 child. The weighted advance guard
is explicit and is not inferred from the late weight alone. -/
theorem prune (laws : ScalarLaws K) (i j : Fin (n+1))
    (ordered : i.val < j.val) (A : Vec K (n+1) → Vec K (n+1))
    (b : Vec K (n+1) → K) (ha : LinearStage A) (hs : Strict A)
    (hb : LinearOutput b) (ghost : b (basis j)=0) (col : b (A (basis j))=0)
    (m : Nat) (agree : ∀ t, grade t ≤ m → eval A t i = eval A t j) :
    ∃ (A' : Vec K n → Vec K n) (b' : Vec K n → K),
      LinearStage A' ∧ Strict A' ∧ LinearOutput b' ∧
      ∀ t, grade t ≤ m+2 → b' (eval A' t) = b (eval A t) := by
  exact ⟨removeStage i j A, removeOutput j b, removeLinear laws i j A ha,
    removeStrict i j ordered A hs, removeOutputLinear laws j b hb,
    removeRead laws i j ordered A b ha hb ghost col m agree⟩

theorem pruneOrderTen (laws : ScalarLaws K) (i j : Fin (n+1))
    (ordered : i.val < j.val) (A : Vec K (n+1) → Vec K (n+1))
    (b : Vec K (n+1) → K) (ha : LinearStage A) (hs : Strict A)
    (hb : LinearOutput b) (ghost : b (basis j)=0) (col : b (A (basis j))=0)
    (agree : ∀ t, grade t ≤ 7 → eval A t i = eval A t j) :
    ∃ (A' : Vec K n → Vec K n) (b' : Vec K n → K),
      LinearStage A' ∧ Strict A' ∧ LinearOutput b' ∧
      (∀ a, b' (basis a) = b (basis (skip j a))) ∧
      ∀ t, grade t ≤ 9 → b' (eval A' t) = b (eval A t) := by
  exact ⟨removeStage i j A, removeOutput j b, removeLinear laws i j A ha,
    removeStrict i j ordered A hs, removeOutputLinear laws j b hb,
    fun a => retainedWeight j a b, removeRead laws i j ordered A b ha hb ghost col 7 agree⟩

end RKResearch.ERKLateDuplicatePruning

#print axioms RKResearch.ERKLateDuplicatePruning.patchEval
#print axioms RKResearch.ERKLateDuplicatePruning.prune
#print axioms RKResearch.ERKLateDuplicatePruning.pruneOrderTen
