module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Abel

@[expose] public section

/-! The finite graded-state part of the square circuit. The proof does not
depend on a particular polynomial functional, choice of sites, or field.
For a batch with d coordinates, only moments of degrees s ≤ t-k have
to remain correct at grade k. The single degree-d feedback relation
is then used only when all of its prerequisite moments are valid. -/

namespace RKResearch.Certified.Graded.SquareCircuit

open scoped BigOperators

variable {R : Type*} [CommRing R] {F : Type*}

/-- The moments stored in the finite rectangle of batches and tests.
The unused coordinates of the total function have no significance. -/
def Valid (d W k : ℕ) (mom : F → ℕ → ℕ → R) (f : F)
    (u : ℕ → ℕ → R) : Prop :=
  ∀ t s, t < W → s < d → k+s ≤ t → u t s = mom f t s

def localFeedback (d : ℕ) (a : ℕ → ℕ → R)
    (u : ℕ → ℕ → R) (t : ℕ) : R :=
  ∑ s ∈ Finset.range d, a t s * u t s

/-- Degree-d moment recovery from one monic relation. Index r refers
to the delay r+1, whose polynomial has degree at most d-r-1. -/
def feedback (d : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (u : ℕ → ℕ → R) (t : ℕ) : R :=
  localFeedback d a u t +
    ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range (d-r), q t r s * u (t-r-1) s

def advanceB (u : ℕ → ℕ → R) (t s : ℕ) : R :=
  if t=0 then 0 else u (t-1) s

def advanceX (d W : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (u : ℕ → ℕ → R) (t s : ℕ) : R :=
  (if s+1<d then u t (s+1) else if d ≤ t then feedback d a q u t else localFeedback d a u t)
    - (W-1-t : ℕ) * advanceB u t s

omit [CommRing R] in
theorem valid_weaken {d W k l : ℕ} {mom : F → ℕ → ℕ → R}
    {f : F} {u : ℕ → ℕ → R} (valid : Valid d W k mom f u)
    (h : k ≤ l) : Valid d W l mom f u :=
  fun t s ht hs hls => valid t s ht hs (by omega)

theorem feedback_valid {d W k t : ℕ} {mom : F → ℕ → ℕ → R} {f : F}
    {a : ℕ → ℕ → R} {q : ℕ → ℕ → ℕ → R} {u : ℕ → ℕ → R}
    (valid : Valid d W k mom f u) (ht : t < W) (hk : k+d ≤ t) :
    feedback d a q u t = feedback d a q (mom f) t := by
  unfold feedback localFeedback
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [valid t s ht hs' (by omega)]
  · apply Finset.sum_congr rfl
    intro r hr
    have hr' := Finset.mem_range.mp hr
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [valid (t-r-1) s (by omega) (by omega) (by omega)]

theorem advanceB_valid {d W k : ℕ} {mom : F → ℕ → ℕ → R}
    {B : F → F} {f : F} {u : ℕ → ℕ → R}
    (valid : Valid d W k mom f u)
    (shift : ∀ t s, 0 < t → t < W → s < d →
      mom (B f) t s = mom f (t-1) s) :
    Valid d W (k+1) mom (B f) (advanceB u) := by
  intro t s ht hs hk
  have hpos : 0 < t := by omega
  rw [advanceB, ite_eq_right (by omega : t ≠ 0), shift t s hpos ht hs,
    valid (t-1) s (by omega) hs (by omega)]

theorem advanceX_valid {d W k : ℕ} {mom : F → ℕ → ℕ → R}
    {X : F → F} {f : F} {u : ℕ → ℕ → R}
    {a : ℕ → ℕ → R} {q : ℕ → ℕ → ℕ → R}
    (valid : Valid d W k mom f u)
    (commute : ∀ t s, 0 < t → t < W → s < d →
      mom (X f) t s = mom f t (s+1) - (W-1-t : ℕ) * mom f (t-1) s)
    (recover : ∀ t, t < W → k+d ≤ t →
      mom f t d = feedback d a q (mom f) t) :
    Valid d W (k+1) mom (X f) (advanceX d W a q u) := by
  intro t s ht hs hk
  rw [commute t s (by omega) ht hs, advanceX, advanceB,
    ite_eq_right (by omega : t ≠ 0), valid (t-1) s (by omega) hs (by omega)]
  split
  · rename_i h
    rw [valid t (s+1) ht h (by omega)]
  · rename_i h
    have heq : s+1=d := by omega
    rw [ite_eq_left (by omega : d ≤ t), heq,
      feedback_valid valid ht (by omega), recover t ht (by omega)]

/-- False denotes the primitive and true denotes the clock. The head
of the list acts first, so length counts the grade consumed. -/
def modelWord (B X : F → F) : List Bool → F → F
  | [], f => f
  | b::bs, f => modelWord B X bs (if b then X f else B f)

def stateWord (d W : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R) :
    List Bool → (ℕ → ℕ → R) → ℕ → ℕ → R
  | [], u => u
  | b::bs, u => stateWord d W a q bs
      (if b then advanceX d W a q u else advanceB u)

theorem word_valid {d W n : ℕ} {mom : F → ℕ → ℕ → R}
    {B X : F → F} {a : ℕ → ℕ → R} {q : ℕ → ℕ → ℕ → R}
    {eligible : ℕ → F → Prop}
    (shift : ∀ k f t s, eligible k f → 0 < t → t < W → s < d →
      mom (B f) t s = mom f (t-1) s)
    (commute : ∀ k f t s, eligible k f → 0 < t → t < W → s < d →
      mom (X f) t s = mom f t (s+1) - (W-1-t : ℕ) * mom f (t-1) s)
    (recover : ∀ k f t, eligible k f → t < W → k+d ≤ t →
      mom f t d = feedback d a q (mom f) t)
    (growB : ∀ k f, eligible k f → eligible (k+1) (B f))
    (growX : ∀ k f, eligible k f → eligible (k+1) (X f))
    (bs : List Bool) (k : ℕ) (f : F) (u : ℕ → ℕ → R)
    (hf : eligible k f) (valid : Valid d W k mom f u)
    (hn : k+bs.length ≤ n) :
    Valid d W n mom (modelWord B X bs f) (stateWord d W a q bs u) := by
  induction bs generalizing k f u with
  | nil => exact valid_weaken valid (by simpa using hn)
  | cons b bs ih =>
    have hlen : k+1+bs.length ≤ n := by simp only [List.length_cons] at hn; omega
    cases b
    · simpa only [modelWord, stateWord, Bool.false_eq_true, ite_false] using
        ih (k+1) (B f) (advanceB u) (growB k f hf)
          (advanceB_valid valid (fun t s => shift k f t s hf)) hlen
    · simpa only [modelWord, stateWord, ite_true] using
        ih (k+1) (X f) (advanceX d W a q u) (growX k f hf)
          (advanceX_valid valid (fun t s => commute k f t s hf)
            (fun t => recover k f t hf)) hlen

theorem word_eligible {B X : F → F} {eligible : ℕ → F → Prop}
    (growB : ∀ k f, eligible k f → eligible (k+1) (B f))
    (growX : ∀ k f, eligible k f → eligible (k+1) (X f))
    (bs : List Bool) (k : ℕ) (f : F) (hf : eligible k f) :
    eligible (k+bs.length) (modelWord B X bs f) := by
  induction bs generalizing k f with
  | nil => simpa [modelWord] using hf
  | cons b bs ih =>
    cases b
    · simpa [modelWord, Nat.add_assoc, Nat.add_comm 1] using
        ih (k+1) (B f) (growB k f hf)
    · simpa [modelWord, Nat.add_assoc, Nat.add_comm 1] using
        ih (k+1) (X f) (growX k f hf)

/-- Two total-function states agree on the finite rectangle. -/
def RectEq (d W : ℕ) (u v : ℕ → ℕ → R) : Prop :=
  ∀ t s, t < W → s < d → u t s = v t s

theorem feedback_congr {d W t : ℕ} {u v : ℕ → ℕ → R}
    (eq : RectEq d W u v) (ht : t < W)
    (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R) :
    feedback d a q u t = feedback d a q v t := by
  unfold feedback localFeedback
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    rw [eq t s ht (Finset.mem_range.mp hs)]
  · apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [eq (t-r-1) s (by omega) (by omega)]

theorem advanceB_congr {d W : ℕ} {u v : ℕ → ℕ → R}
    (eq : RectEq d W u v) : RectEq d W (advanceB u) (advanceB v) := by
  intro t s ht hs
  unfold advanceB
  split
  · rfl
  · exact eq (t-1) s (by omega) hs

theorem advanceX_congr {d W : ℕ} {u v : ℕ → ℕ → R}
    (eq : RectEq d W u v) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R) :
    RectEq d W (advanceX d W a q u) (advanceX d W a q v) := by
  intro t s ht hs
  unfold advanceX
  rw [advanceB_congr eq t s ht hs]
  split
  · rename_i h
    rw [eq t (s+1) ht h]
  · split
    · rw [feedback_congr eq ht a q]
    · unfold localFeedback
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [eq t j ht (Finset.mem_range.mp hj)]

/-- The state can be stored in exactly dW scalar coordinates. -/
def restrictState (d W : ℕ) (u : ℕ → ℕ → R) : Fin W → Fin d → R :=
  fun t s => u t.val s.val

def extendState {d W : ℕ} (u : Fin W → Fin d → R) (t s : ℕ) : R :=
  if ht : t < W then if hs : s < d then u ⟨t,ht⟩ ⟨s,hs⟩ else 0 else 0

theorem extend_restrict {d W : ℕ} (u : ℕ → ℕ → R) :
    RectEq d W (extendState (restrictState d W u)) u := by
  intro t s ht hs
  simp [extendState, restrictState, ht, hs]

omit [CommRing R] in
theorem rect_valid {d W k : ℕ} {mom : F → ℕ → ℕ → R} {f : F}
    {u v : ℕ → ℕ → R} (eq : RectEq d W u v)
    (valid : Valid d W k mom f v) : Valid d W k mom f u := by
  intro t s ht hs hk
  exact (eq t s ht hs).trans (valid t s ht hs hk)

/-- Implement one letter by extending, applying, and restricting.
All extensions give the same finite result by the congruence lemmas. -/
def finiteStep (d W : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (b : Bool) (u : Fin W → Fin d → R) : Fin W → Fin d → R :=
  restrictState d W (if b then advanceX d W a q (extendState u)
    else advanceB (extendState u))

def finiteWord (d W : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R) :
    List Bool → (Fin W → Fin d → R) → Fin W → Fin d → R
  | [], u => u
  | b::bs, u => finiteWord d W a q bs (finiteStep d W a q b u)

theorem finiteWord_correct {d W : ℕ} {u v : ℕ → ℕ → R}
    (eq : RectEq d W u v) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (bs : List Bool) :
    RectEq d W (extendState (finiteWord d W a q bs (restrictState d W u)))
      (stateWord d W a q bs v) := by
  induction bs generalizing u v with
  | nil =>
    intro t s ht hs
    exact (extend_restrict u t s ht hs).trans (eq t s ht hs)
  | cons b bs ih =>
    have he : RectEq d W (extendState (restrictState d W u)) v :=
      fun t s ht hs => (extend_restrict u t s ht hs).trans (eq t s ht hs)
    cases b
    · simpa only [finiteWord, finiteStep, stateWord, Bool.false_eq_true, ite_false] using
        ih (advanceB_congr he)
    · simpa only [finiteWord, finiteStep, stateWord, ite_true] using
        ih (advanceX_congr he a q)

/-- A square-circuit instance packages the polynomial-specific
identities. The finite state theorem consumes only these identities. -/
structure Model (d W : ℕ) where
  mom : F → ℕ → ℕ → R
  B : F → F
  X : F → F
  a : ℕ → ℕ → R
  q : ℕ → ℕ → ℕ → R
  eligible : ℕ → F → Prop
  shift : ∀ k f t s, eligible k f → 0 < t → t < W → s < d →
    mom (B f) t s = mom f (t-1) s
  commute : ∀ k f t s, eligible k f → 0 < t → t < W → s < d →
    mom (X f) t s = mom f t (s+1) - (W-1-t : ℕ) * mom f (t-1) s
  recover : ∀ k f t, eligible k f → t < W → k+d ≤ t →
    mom f t d = feedback d a q (mom f) t
  growB : ∀ k f, eligible k f → eligible (k+1) (B f)
  growX : ∀ k f, eligible k f → eligible (k+1) (X f)
  monotone : ∀ k l f, k ≤ l → eligible k f → eligible l f

theorem Model.finite_valid {d W n : ℕ} (M : Model (R:=R) (F:=F) d W)
    (bs : List Bool) (f : F) (hf : M.eligible 0 f) (hn : bs.length ≤ n) :
    Valid d W n M.mom (modelWord M.B M.X bs f)
      (extendState (finiteWord d W M.a M.q bs (restrictState d W (M.mom f)))) := by
  apply rect_valid (finiteWord_correct (fun _ _ _ _ => rfl) M.a M.q bs)
  exact word_valid M.shift M.commute M.recover M.growB M.growX bs 0 f (M.mom f)
    hf (fun _ _ _ _ _ => rfl) (by simpa using hn)

/-- One terminal readout works for every shorter word. It only needs
to be correct on the eligible terminal model space. -/
theorem Model.finite_readout {d W n : ℕ} (M : Model (R:=R) (F:=F) d W)
    (decode : (Fin W → Fin d → R) → F)
    (readout : ∀ f u, M.eligible n f → Valid d W n M.mom f (extendState u) →
      decode u = f)
    (bs : List Bool) (f : F) (hf : M.eligible 0 f) (hn : bs.length ≤ n) :
    decode (finiteWord d W M.a M.q bs (restrictState d W (M.mom f))) =
      modelWord M.B M.X bs f := by
  apply readout
  · exact M.monotone _ _ _ (by omega) (word_eligible M.growB M.growX bs 0 f hf)
  · exact M.finite_valid bs f hf hn

theorem feedback_add (d : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (u v : ℕ → ℕ → R) (t : ℕ) :
    feedback d a q (u+v) t = feedback d a q u t + feedback d a q v t := by
  simp only [feedback, localFeedback, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ac_rfl

theorem feedback_smul (d : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (c : R) (u : ℕ → ℕ → R) (t : ℕ) :
    feedback d a q (c • u) t = c * feedback d a q u t := by
  simp only [feedback, localFeedback, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  simp only [mul_left_comm]

theorem localFeedback_add (d : ℕ) (a : ℕ → ℕ → R)
    (u v : ℕ → ℕ → R) (t : ℕ) :
    localFeedback d a (u+v) t = localFeedback d a u t + localFeedback d a v t := by
  simp only [localFeedback, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem localFeedback_smul (d : ℕ) (a : ℕ → ℕ → R)
    (c : R) (u : ℕ → ℕ → R) (t : ℕ) :
    localFeedback d a (c • u) t = c * localFeedback d a u t := by
  simp only [localFeedback, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem advanceB_add (u v : ℕ → ℕ → R) :
    advanceB (u+v) = advanceB u + advanceB v := by
  funext t s
  simp only [advanceB, Pi.add_apply]
  split <;> simp

theorem advanceB_smul (c : R) (u : ℕ → ℕ → R) :
    advanceB (c • u) = c • advanceB u := by
  funext t s
  simp only [advanceB, Pi.smul_apply, smul_eq_mul]
  split <;> simp

theorem advanceX_add (d W : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (u v : ℕ → ℕ → R) :
    advanceX d W a q (u+v) = advanceX d W a q u + advanceX d W a q v := by
  funext t s
  simp only [advanceX, advanceB_add, Pi.add_apply, feedback_add, localFeedback_add, mul_add]
  split
  · abel
  · split <;> abel

theorem advanceX_smul (d W : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (c : R) (u : ℕ → ℕ → R) :
    advanceX d W a q (c • u) = c • advanceX d W a q u := by
  funext t s
  simp only [advanceX, advanceB_smul, Pi.smul_apply, smul_eq_mul, feedback_smul, localFeedback_smul]
  rw [mul_left_comm (↑(W-1-t) : R) c]
  split
  · rw [mul_sub]
  · split <;> simp [mul_sub]

theorem extendState_add {d W : ℕ} (u v : Fin W → Fin d → R) :
    extendState (u+v) = extendState u + extendState v := by
  funext t s
  simp only [extendState, Pi.add_apply]
  split
  · split <;> simp
  · simp

theorem extendState_smul {d W : ℕ} (c : R) (u : Fin W → Fin d → R) :
    extendState (c • u) = c • extendState u := by
  funext t s
  simp only [extendState, Pi.smul_apply]
  split
  · split <;> simp
  · simp

/-- Both finite letters are linear maps on precisely the claimed state
space, so they may be represented by matrices without additional probes. -/
def finiteLetter (d W : ℕ) (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R)
    (b : Bool) : (Fin W → Fin d → R) →ₗ[R] (Fin W → Fin d → R) where
  toFun := finiteStep d W a q b
  map_add' u v := by
    cases b <;> simp only [finiteStep, extendState_add, advanceB_add, advanceX_add,
      Bool.false_eq_true, ite_false, ite_true] <;> rfl
  map_smul' c u := by
    cases b <;> simp only [finiteStep, extendState_smul, advanceB_smul, advanceX_smul,
      Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- If the preceding batches vanish, the primitive letter contributes
nothing to the current batch. -/
theorem advanceB_strict {d t s : ℕ} {u : ℕ → ℕ → R} (hs : s < d)
    (before : ∀ i j, i < t → j < d → u i j = 0) :
    advanceB u t s = 0 := by
  unfold advanceB
  split
  · rfl
  · exact before _ _ (by omega) hs

/-- The diagonal clock block is exactly the companion action even in
the initial batches where delayed feedback is disabled. -/
theorem advanceX_companion {d W t s : ℕ} {u : ℕ → ℕ → R}
    (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R) (hs : s < d)
    (before : ∀ i j, i < t → j < d → u i j = 0) :
    advanceX d W a q u t s =
      if s+1<d then u t (s+1) else localFeedback d a u t := by
  rw [advanceX, advanceB_strict hs before, mul_zero, sub_zero]
  split
  · rfl
  · split
    · unfold feedback
      have hz : (∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (d-r),
          q t r j * u (t-r-1) j) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        apply Finset.sum_eq_zero
        intro j hj
        have hr' := Finset.mem_range.mp hr
        have hj' := Finset.mem_range.mp hj
        rw [before _ _ (by omega) (by omega), mul_zero]
      rw [hz, add_zero]
    · rfl

/-- Evaluation at a root of the monic feedback polynomial is an
eigenvector of its diagonal clock block. -/
theorem companion_eigen {d W t s : ℕ} {u : ℕ → ℕ → R}
    (a : ℕ → ℕ → R) (q : ℕ → ℕ → ℕ → R) (x : R) (hs : s < d)
    (before : ∀ i j, i < t → j < d → u i j = 0)
    (row : ∀ j < d, u t j = x^j)
    (root : x^d = ∑ j ∈ Finset.range d, a t j * x^j) :
    advanceX d W a q u t s = x * u t s := by
  rw [advanceX_companion a q hs before, row s hs]
  split
  · rename_i h
    rw [row _ h, pow_succ']
  · rename_i h
    have hd : d = s+1 := by omega
    rw [← pow_succ', ← hd, root]
    unfold localFeedback
    apply Finset.sum_congr rfl
    intro j hj
    rw [row j (Finset.mem_range.mp hj)]

end RKResearch.Certified.Graded.SquareCircuit
