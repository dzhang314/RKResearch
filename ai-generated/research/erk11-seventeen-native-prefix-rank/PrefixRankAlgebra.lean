module

public import Init

@[expose] public section

namespace ERK11PrefixRank
open Lean.Grind
variable {K : Type} [CommRing K]

def sumN : Nat→(Nat→K)→K
  | 0,_ => 0
  | n+1,f => sumN n f + f n

theorem sumN_zero (n : Nat) (f : Nat→K) (h : ∀ j<n,f j=0) :
    sumN n f=0 := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [sumN,ih (fun j hj=>h j (by omega)),h n (by omega)]
    grind

theorem sumN_one (n i : Nat) (f : Nat→K)
    (hi : i<n) (h : ∀ j<n,j≠i→f j=0) : sumN n f=f i := by
  induction n with
  | zero=>omega
  | succ n ih =>
    rw [sumN]
    by_cases e : i=n
    · subst i
      rw [sumN_zero n f (fun j hj => h j (by omega) (by omega))]
      grind
    · rw [ih (by omega) (fun j hj hne => h j (by omega) hne),
        h n (by omega) (by omega)]
      grind

def kernel (n : Nat) (a : Nat→Nat→K) (z : Nat→K) : Prop :=
  ∀ i<n,sumN n (fun j=>a i j*z j)=0

def step (a : Nat→Nat→K) (k : Nat) (v : K) (i j : Nat) : K :=
  if i≤k then a i j else a i j - (a i k*v)*a k j

theorem elimination_reads (n : Nat) (a : Nat→Nat→K) (z : Nat→K)
    (i k : Nat) (v : K) :
    sumN n (fun j=>(a i j-v*a k j)*z j) =
      sumN n (fun j=>a i j*z j)-v*sumN n (fun j=>a k j*z j) := by
  induction n with
  | zero=>simp only [sumN]; grind
  | succ n ih=>simp only [sumN,ih]; grind

theorem step_kernel (n k : Nat) (hk : k<n) (v : K) (a : Nat→Nat→K)
    (z : Nat→K) (h : kernel n a z) : kernel n (step a k v) z := by
  intro i hi
  by_cases ik : i≤k
  · simp only [step,if_pos ik]
    exact h i hi
  · simp only [step,if_neg ik]
    rw [elimination_reads,h i hi,h k hk]; grind

def below (n k : Nat) (a : Nat→Nat→K) : Prop :=
  ∀ i<n,∀ j<k,j<i→a i j=0

theorem step_below (n k : Nat) (v : K) (a : Nat→Nat→K)
    (h : below n k a) (p : a k k*v=1) : below n (k+1) (step a k v) := by
  intro i hi j hj hji
  by_cases ik : i≤k
  · simp only [step,if_pos ik]
    exact h i hi j (by omega) hji
  · simp only [step,if_neg ik]
    by_cases e : j=k
    · subst j
      calc
        _ = a i k-a i k*(a k k*v) := by grind
        _ = _ := by rw [p]; grind
    · rw [h i hi j (by omega) hji,h k (by omega) j (by omega) (by omega)]
      grind

def eliminated (a : Nat→Nat→K) (iv : Nat→K) : Nat→(Nat→Nat→K)
  | 0 => a
  | k+1 => step (eliminated a iv k) k (iv k)

theorem preserves (n : Nat) (a : Nat→Nat→K) (iv z : Nat→K) (h : kernel n a z)
    (m : Nat) (hm : m≤n) : kernel n (eliminated a iv m) z := by
  induction m with
  | zero=>exact h
  | succ m ih=>
    exact step_kernel n m (by omega) (iv m) (eliminated a iv m) z (ih (by omega))

theorem triangular (n : Nat) (a : Nat→Nat→K) (iv : Nat→K)
    (h : ∀ k<n,eliminated a iv k k k * iv k=1)
    (m : Nat) (hm : m≤n) : below n m (eliminated a iv m) := by
  induction m with
  | zero=>intro i hi j hj; omega
  | succ m ih=>
    exact step_below n m (iv m) (eliminated a iv m) (ih (by omega)) (h m (by omega))

theorem fixed_row (a : Nat→Nat→K) (iv : Nat→K) (j : Nat)
    (m i : Nat) (hi : i≤m) : eliminated a iv m i j=eliminated a iv i i j := by
  induction m generalizing i with
  | zero=>
    have e : i=0 := by omega
    subst i
    rfl
  | succ m ih=>
    by_cases e : i=m+1
    · subst i
      rfl
    · have g : i≤m := by omega
      change step (eliminated a iv m) m (iv m) i j=eliminated a iv i i j
      rw [step,if_pos g,ih i g]

theorem upper_kernel_zero (n : Nat) (a : Nat→Nat→K)
    (iv z : Nat→K) (h : below n n a) (hp : ∀ j<n,a j j*iv j=1)
    (hq : kernel n a z) : ∀ j<n,z j=0 := by
  have t : ∀ gap i, i<n → n-i=gap → z i=0 := by
    intro gap
    induction gap using Nat.strongRecOn with
    | ind gap ih=>
      intro i hi e
      have ht : sumN n (fun j=>a i j*z j)=a i i*z i := by
        apply sumN_one n i _ hi
        intro j hj hne
        by_cases lower : j<i
        · rw [h i hi j hj lower]; grind
        · have hgap : n-j<gap := by omega
          rw [ih (n-j) hgap j hj rfl]; grind
      rw [hq i hi] at ht
      calc
        _ = (a i i*z i)*iv i := by
          have u := hp i hi
          grind
        _ = _ := by rw [←ht]; grind
  intro i hi
  exact t (n-i) i hi rfl

/-- Replayed pivots with true unit witnesses exclude any nonzero covector
annihilating the literal sample rows. The statement needs no determinant
API, ordering of the scalar clock values, or numerical orientation change. -/
theorem gaussian_kernel_zero (n : Nat) (a : Nat→Nat→K)
    (iv z : Nat→K) (hp : ∀ k<n,eliminated a iv k k k * iv k=1)
    (hq : kernel n a z) : ∀ i<n,z i=0 := by
  apply upper_kernel_zero n (eliminated a iv n) iv z (triangular n a iv hp n (by omega)) _
    (preserves n a iv z hq n (by omega))
  intro j hj
  rw [fixed_row a iv j n j (by omega)]
  exact hp j hj

#print axioms gaussian_kernel_zero
end ERK11PrefixRank

