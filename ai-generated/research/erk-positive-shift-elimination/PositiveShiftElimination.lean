module

public import Init

/-! Abstract triangular reconstruction of positive-shift output rows, using only Init.
The ambient coefficient-field/module and its actual linear image are parameters;
no domain-specific rooted-tree propagation is assumed as a theorem here. -/

@[expose] public section
namespace ERKPositiveShift
universe u v

/-- The laws used by elimination on an actual vector space or on a coefficient-row image.
They follow from ordinary additive cancellation, nonzero scalar inversion, and linearity. -/
structure LinearImage (K : Type u) (V : Type v) where
  zK : K
  zV : V
  plus : V → V → V
  minus : V → V → V
  smul : K → V → V
  inv : K → K
  sub_add : ∀ x y, minus (plus x y) y = x
  inv_mul : ∀ a x, a ≠ zK → smul (inv a) (smul a x) = x
  paid : V → Prop
  zero_paid : paid zV
  add_paid : ∀ {x y}, paid x → paid y → paid (plus x y)
  sub_paid : ∀ {x y}, paid x → paid y → paid (minus x y)
  mul_paid : ∀ a {x}, paid x → paid (smul a x)

variable {K : Type u} {V : Type v} (M : LinearImage K V)

def terms (read : Nat → V) : List (Nat × K) → V
  | [] => M.zV
  | (i, a) :: tail => M.plus (M.smul a (read i)) (terms read tail)

theorem terms_paid {read : Nat → V} (t : List (Nat × K))
    (h : ∀ q ∈ t, M.paid (read q.1)) : M.paid (terms M read t) := by
  induction t with
  | nil => exact M.zero_paid
  | cons hd tl ih =>
    rcases hd with ⟨j, a⟩
    apply M.add_paid
    · exact M.mul_paid a (h (j, a) (by simp))
    · apply ih
      intro q hq
      exact h q (by simp [hq])

/-- Remove all higher terms and invert the nonzero leading scalar. -/
theorem peel {read : Nat → V} {j : Nat} {a : K} {tail : List (Nat × K)}
    (ha : a ≠ M.zK)
    (hm : M.paid (M.plus (M.smul a (read j)) (terms M read tail)))
    (ht : ∀ q ∈ tail, M.paid (read q.1)) : M.paid (read j) := by
  have hs := M.sub_paid hm (terms_paid M tail ht)
  rw [M.sub_add] at hs
  have hx := M.mul_paid (M.inv a) hs
  rwa [M.inv_mul a (read j) ha] at hx

/-- If the paid masks have the correct leading shift and all other terms are higher,
the original paid interval at and above e recovers all positive shifts up to d.
The sequence read j may already incorporate an arbitrary base shift k. -/
theorem all_positive_from_masks
    (read : Nat → V) (d e : Nat)
    (upper : ∀ j, e ≤ j → j ≤ d → M.paid (read j))
    (mask : ∀ j, 0 < j → j < e → j ≤ d →
      ∃ (a : K) (tail : List (Nat × K)),
        a ≠ M.zK ∧
        (∀ q ∈ tail, j < q.1 ∧ q.1 ≤ d) ∧
        M.paid (M.plus (M.smul a (read j)) (terms M read tail))) :
    ∀ j, 0 < j → j ≤ d → M.paid (read j) := by
  have H : ∀ n j, d - j = n → 0 < j → j ≤ d → M.paid (read j) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j hdist hj hd
      by_cases h : e ≤ j
      · exact upper j h hd
      · obtain ⟨a, tail, ha, supp, hm⟩ := mask j hj (by omega) hd
        apply peel M ha hm
        intro q hq
        obtain ⟨hlo, hhi⟩ := supp q hq
        exact ih (d-q.1) (by omega) q.1 rfl (by omega) hhi
  exact fun j hj hd => H (d-j) j rfl hj hd

/-- Factor each mask as Y^j times a product of linear factors with nonzero constants.
The lists keep uncollected upper terms, so cancellation among them causes no difficulty. -/
structure Scalars (K : Type u) where
  zero : K
  one : K
  mul : K → K → K
  one_nz : one ≠ zero
  nz_mul : ∀ {a b}, a ≠ zero → b ≠ zero → mul a b ≠ zero

variable (R : Scalars K)

/-- Multiplying an uncollected polynomial by a+bY. The first value is its constant;
the list records only the terms of positive degree. -/
def factorExpansion : List (K × K) → K × List (Nat × K)
  | [] => (R.one, [])
  | (a,b)::fs =>
    let (c, t) := factorExpansion fs
    (R.mul a c, (1, R.mul b c) ::
      (t.map (fun q => (q.1, R.mul a q.2)) ++
       t.map (fun q => (q.1+1, R.mul b q.2))))

theorem leading_nz (fs : List (K × K)) (h : ∀ f ∈ fs, f.1 ≠ R.zero) :
    (factorExpansion R fs).1 ≠ R.zero := by
  induction fs with
  | nil => exact R.one_nz
  | cons f fs ih =>
    rcases f with ⟨a,b⟩
    apply R.nz_mul
    · exact h (a,b) (by simp)
    · apply ih
      intro q hq
      exact h q (by simp [hq])

theorem factor_support (fs : List (K × K)) :
    ∀ q ∈ (factorExpansion R fs).2, 0 < q.1 ∧ q.1 ≤ fs.length := by
  induction fs with
  | nil => simp [factorExpansion]
  | cons f fs ih =>
    rcases f with ⟨a,b⟩
    intro q hq
    simp only [factorExpansion, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with h | hh
    · subst q
      simp
    · rcases hh with h | h
      · obtain ⟨w, hw, rfl⟩ := h
        obtain ⟨lo,hi⟩ := ih w hw
        simp only [List.length_cons]
        exact ⟨lo,by omega⟩
      · obtain ⟨w, hw, rfl⟩ := h
        obtain ⟨_,hi⟩ := ih w hw
        simp only [List.length_cons]
        exact ⟨by omega,by omega⟩

def shiftedTail (j : Nat) (fs : List (K × K)) : List (Nat × K) :=
  (factorExpansion R fs).2.map (fun q => (j+q.1,q.2))

/-- Specialization to the distinct nonendpoint suffix factors.
The sole factor Y from the endpoint and the j−1 extra powers supply the shift j.
The geometric bound on the number of distinct nonendpoints is fs.length ≤ d−e. -/
theorem squarefree_mask_interpolation
    (read : Nat → V) (d e : Nat) (fs : List (K × K))
    (sameZero : R.zero = M.zK)
    (hlen : fs.length + e ≤ d)
    (hconst : ∀ f ∈ fs, f.1 ≠ R.zero)
    (upper : ∀ j, e ≤ j → j ≤ d → M.paid (read j))
    (actual : ∀ j, 0 < j → j < e → j ≤ d →
      M.paid (M.plus (M.smul (factorExpansion R fs).1 (read j))
              (terms M read (shiftedTail R j fs)))) :
    ∀ j, 0 < j → j ≤ d → M.paid (read j) := by
  apply all_positive_from_masks M read d e upper
  intro j hj he hd
  refine ⟨(factorExpansion R fs).1, shiftedTail R j fs, ?_, ?_, actual j hj he hd⟩
  · rw [← sameZero]
    exact leading_nz R fs hconst
  · intro q hq
    simp only [shiftedTail, List.mem_map] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨lo,hi⟩ := factor_support R fs w hw
    exact ⟨by omega,by omega⟩
#print axioms squarefree_mask_interpolation
end ERKPositiveShift
