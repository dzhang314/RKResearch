module
public import RKCert.TreeMoments

@[expose] public section

/-! Chronological support and rank-one path identities for strictly lower
triangular stage operators. All statements in this file are algebraic; they
require neither order conditions nor nonzero path factors. -/

namespace RKCert.NearOrder
open RKCert.Paired
open scoped BigOperators

section Support

variable {R : Type*} [CommSemiring R] {s : ℕ}

def ColumnFrom (v : Vec R s) (k : ℕ) : Prop :=
  ∀ i : Fin s, i.val < k → v i = 0

def RowThrough (w : Vec R s) (k : ℕ) : Prop :=
  ∀ i : Fin s, k < i.val → w i = 0

theorem mat_from_succ {A : Fin s → Fin s → R} (ha : StrictLower A)
    {v : Vec R s} {k : ℕ} (hv : ColumnFrom v k) :
    ColumnFrom (mat A v) (k + 1) := by
  intro i hi
  rw [mat_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i.val ≤ j.val
  · rw [ha i j hj, zero_mul]
  · rw [hv j (by omega), mul_zero]

theorem mat_at_first {A : Fin s → Fin s → R} (ha : StrictLower A)
    {v : Vec R s} {i j : Fin s} (hv : ColumnFrom v j.val)
    (hij : i.val = j.val + 1) :
    mat A v i = A i j * v j := by
  rw [mat_apply]
  apply Finset.sum_eq_single j
  · intro l _ hlj
    by_cases hl : i.val ≤ l.val
    · rw [ha i l hl, zero_mul]
    · have hn : l.val ≠ j.val := fun h => hlj (Fin.ext h)
      rw [hv l (by omega), mul_zero]
  · simp

theorem row_at_single {u v : Vec R s} {i : Fin s}
    (hu : RowThrough u i.val) (hv : ColumnFrom v i.val) :
    row u v = u i * v i := by
  rw [row_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hn : j.val ≠ i.val := fun h => hji (Fin.ext h)
    by_cases hj : j.val < i.val
    · rw [hv j hj, mul_zero]
    · rw [hu j (by omega), zero_mul]
  · simp

/-- One adjacent matrix coefficient, extended by zero outside the stage range. -/
def adjacent (A : Fin s → Fin s → R) (k : ℕ) : R :=
  if hk : k + 1 < s then A ⟨k + 1, hk⟩ ⟨k, by omega⟩ else 0

theorem adjacent_eq {A : Fin s → Fin s → R} {i j : Fin s}
    (hij : i.val = j.val + 1) :
    adjacent A j.val = A i j := by
  have hk : j.val + 1 < s := by omega
  rw [adjacent, dif_pos hk]
  have hi : (⟨j.val + 1, hk⟩ : Fin s) = i := Fin.ext hij.symm
  have hj : (⟨j.val, by omega⟩ : Fin s) = j := Fin.ext rfl
  rw [hi, hj]

/-- Product of the coefficients on the unique consecutive path of length n. -/
def path (A : Fin s → Fin s → R) (j : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => adjacent A (j + n) * path A j n

@[simp] theorem path_zero (A : Fin s → Fin s → R) (j : ℕ) :
    path A j 0 = 1 := rfl

theorem path_add (A : Fin s → Fin s → R) (j n m : ℕ) :
    path A j (n + m) = path A (j + n) m * path A j n := by
  induction m with
  | zero => simp
  | succ m ih =>
    change adjacent A (j+(n+m)) * path A j (n+m) =
      (adjacent A ((j+n)+m) * path A (j+n) m) * path A j n
    rw [ih, show j+(n+m)=(j+n)+m by omega]
    ac_rfl

theorem mat_pow_from {A : Fin s → Fin s → R} (ha : StrictLower A)
    {v : Vec R s} {k : ℕ} (hv : ColumnFrom v k) (n : ℕ) :
    ColumnFrom (((mat A : Module.End R (Vec R s)) ^ n) v) (k + n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    simpa only [Nat.add_succ] using mat_from_succ ha ih

theorem mat_pow_first {A : Fin s → Fin s → R} (ha : StrictLower A)
    {v : Vec R s} (j i : Fin s) (n : ℕ)
    (hv : ColumnFrom v j.val) (hij : i.val = j.val + n) :
    (((mat A : Module.End R (Vec R s)) ^ n) v) i =
      path A j.val n * v j := by
  induction n generalizing i with
  | zero =>
    have hi : i = j := Fin.ext (by omega)
    subst i
    simp
  | succ n ih =>
    let l : Fin s := ⟨j.val + n, by omega⟩
    have hil : i.val = l.val + 1 := by dsimp [l] <;> omega
    have hmid : (((mat A : Module.End R (Vec R s)) ^ n) v) l =
        path A j.val n * v j := ih l rfl
    have hfrom : ColumnFrom (((mat A : Module.End R (Vec R s)) ^ n) v) l.val :=
      mat_pow_from ha hv n
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
      mat_at_first ha hfrom hil, hmid, ← adjacent_eq (A := A) hil]
    simp [path, l, mul_assoc]

/-- A pairing with output support ending at i and input support beginning at j. -/
def pathPair (A : Fin s → Fin s → R) (u v : Fin s → Vec R s)
    (i j : Fin s) : R :=
  row (u i) (((mat A : Module.End R (Vec R s)) ^ (i.val - j.val)) (v j))

theorem pathPair_factor {A : Fin s → Fin s → R} (ha : StrictLower A)
    {u v : Fin s → Vec R s} {i j : Fin s}
    (hu : RowThrough (u i) i.val) (hv : ColumnFrom (v j) j.val)
    (hij : j.val ≤ i.val) :
    pathPair A u v i j =
      u i i * path A j.val (i.val - j.val) * v j j := by
  have hidx : j.val + (i.val - j.val) = i.val := by omega
  have hfrom : ColumnFrom
      (((mat A : Module.End R (Vec R s)) ^ (i.val - j.val)) (v j)) i.val := by
    simpa only [hidx] using mat_pow_from ha hv (i.val - j.val)
  rw [pathPair, row_at_single hu hfrom,
    mat_pow_first ha j i _ hv (by omega)]
  ac_rfl

/-- The basic rank-one identity through an intermediate stage. No path
coefficient or weight is divided by. -/
theorem pathPair_minor {A : Fin s → Fin s → R} (ha : StrictLower A)
    {u v : Fin s → Vec R s}
    (hu : ∀ i : Fin s, RowThrough (u i) i.val)
    (hv : ∀ j : Fin s, ColumnFrom (v j) j.val)
    {i k j : Fin s} (hjk : j.val ≤ k.val) (hki : k.val ≤ i.val) :
    pathPair A u v i j * pathPair A u v k k =
      pathPair A u v i k * pathPair A u v k j := by
  have hij : j.val ≤ i.val := hjk.trans hki
  rw [pathPair_factor ha (hu i) (hv j) hij,
    pathPair_factor ha (hu k) (hv k) le_rfl,
    pathPair_factor ha (hu i) (hv k) hki,
    pathPair_factor ha (hu k) (hv j) hjk]
  have hdiff : i.val - j.val = (k.val - j.val) + (i.val - k.val) := by omega
  have hadd : j.val + (k.val - j.val) = k.val := by omega
  rw [hdiff, path_add, hadd, Nat.sub_self, path_zero]
  ac_rfl

end Support

section ClockMask

variable {R : Type*} [CommRing R] {s : ℕ}

def clockMask (c : Vec R s) (S : Finset (Fin s)) (x : Vec R s) : Vec R s :=
  fun i => (∏ j ∈ S, (c i - c j)) * x i

theorem clockMask_zero_of_mem {c x : Vec R s} {S : Finset (Fin s)}
    {i : Fin s} (hi : i ∈ S) : clockMask c S x i = 0 := by
  unfold clockMask
  rw [Finset.prod_eq_zero hi (sub_self (c i)), zero_mul]

/-- Mask the input to start at j, using all clock factors from the original
left support bound to j-1. -/
def windowInput (c e : Vec R s) (start : ℕ) (j : Fin s) : Vec R s :=
  clockMask c (Finset.univ.filter fun i : Fin s =>
      start ≤ i.val ∧ i.val < j.val) e

/-- Mask the output row to end at i. -/
def windowOutput (c b : Vec R s) (finish : ℕ) (i : Fin s) : Vec R s :=
  clockMask c (Finset.univ.filter fun j : Fin s =>
      i.val < j.val ∧ j.val ≤ finish) b

theorem windowInput_from {c e : Vec R s} {start : ℕ}
    (he : ColumnFrom e start) (j : Fin s) :
    ColumnFrom (windowInput c e start j) j.val := by
  intro i hi
  by_cases hstart : i.val < start
  · simp [windowInput, clockMask, he i hstart]
  · apply clockMask_zero_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hi⟩

theorem windowOutput_through {c b : Vec R s} {finish : ℕ}
    (hb : RowThrough b finish) (i : Fin s) :
    RowThrough (windowOutput c b finish i) i.val := by
  intro j hj
  by_cases hfinish : finish < j.val
  · simp [windowOutput, clockMask, hb j hfinish]
  · apply clockMask_zero_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by omega⟩

theorem window_minor {A : Fin s → Fin s → R} (ha : StrictLower A)
    {c e b : Vec R s} {start finish : ℕ}
    (he : ColumnFrom e start) (hb : RowThrough b finish)
    {i k j : Fin s} (hjk : j.val ≤ k.val) (hki : k.val ≤ i.val) :
    pathPair A (windowOutput c b finish) (windowInput c e start) i j *
        pathPair A (windowOutput c b finish) (windowInput c e start) k k =
      pathPair A (windowOutput c b finish) (windowInput c e start) i k *
        pathPair A (windowOutput c b finish) (windowInput c e start) k j :=
  pathPair_minor ha (windowOutput_through hb) (windowInput_from he) hjk hki

end ClockMask
end RKCert.NearOrder
