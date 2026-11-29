module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Small exact arithmetic used to check the real triangular ingress.
All endpoints are rational; each operation has a real enclosure proof. -/
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval

structure Box where
  lo : ℚ
  hi : ℚ
deriving DecidableEq

def Box.mem (x : ℝ) (b : Box) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)

def scale : ℚ := 10^86

private theorem scale_pos : 0 < scale := by norm_num [scale]

def roundLo (q : ℚ) : ℚ := ((⌊q*scale⌋ : ℤ) : ℚ) / scale
def roundHi (q : ℚ) : ℚ := ((⌈q*scale⌉ : ℤ) : ℚ) / scale

private theorem roundLo_le (q : ℚ) : (roundLo q : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast (div_le_iff₀ scale_pos).mpr (Int.floor_le (q*scale))
private theorem le_roundHi (q : ℚ) : (q : ℝ) ≤ (roundHi q : ℝ) := by
  exact_mod_cast (le_div_iff₀ scale_pos).mpr (Int.le_ceil (q*scale))

def Box.round (b : Box) : Box := ⟨roundLo b.lo,roundHi b.hi⟩

theorem Box.round_mem {x : ℝ} {b : Box} (h : b.mem x) : b.round.mem x :=
  ⟨(roundLo_le b.lo).trans h.1,h.2.trans (le_roundHi b.hi)⟩

def Box.singleton (a : ℚ) : Box := ⟨a,a⟩

theorem Box.singleton_mem (a : ℚ) : (Box.singleton a).mem (a : ℝ) := ⟨le_rfl,le_rfl⟩

def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩

theorem Box.add_mem {a b : Box} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x+y) := by
  exact ⟨by simpa [Box.add] using add_le_add hx.1 hy.1,
    by simpa [Box.add] using add_le_add hx.2 hy.2⟩

def Box.neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩

theorem Box.neg_mem {a : Box} {x : ℝ} (hx : a.mem x) : a.neg.mem (-x) := by
  exact ⟨by simpa [Box.neg] using neg_le_neg hx.2,
    by simpa [Box.neg] using neg_le_neg hx.1⟩

def Box.mul (a b : Box) : Box :=
  Box.round ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
    max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

theorem Box.mul_mem {a b : Box} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x*y) := by
  apply Box.round_mem
  rcases hx with ⟨xl,xu⟩
  rcases hy with ⟨yl,yu⟩
  unfold Box.mem
  simp only [Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  by_cases yp : 0 ≤ y
  · constructor
    · by_cases ap : 0 ≤ (a.lo:ℝ)
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans
          ((mul_le_mul_of_nonneg_left yl ap).trans (mul_le_mul_of_nonneg_right xl yp)))
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_left yu (le_of_not_ge ap)).trans
            (mul_le_mul_of_nonneg_right xl yp)))
    · by_cases ap : 0 ≤ (a.hi:ℝ)
      · exact (mul_le_mul_of_nonneg_right xu yp).trans ((mul_le_mul_of_nonneg_left yu ap).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (mul_le_mul_of_nonneg_right xu yp).trans
          ((mul_le_mul_of_nonpos_left yl (le_of_not_ge ap)).trans
            ((le_max_left _ _).trans (le_max_right _ _)))
  · have yn : y≤0 := le_of_not_ge yp
    constructor
    · by_cases ap : 0 ≤ (a.hi:ℝ)
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans
          ((mul_le_mul_of_nonneg_left yl ap).trans (mul_le_mul_of_nonpos_right xu yn)))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_left yu (le_of_not_ge ap)).trans
            (mul_le_mul_of_nonpos_right xu yn)))
    · by_cases ap : 0 ≤ (a.lo:ℝ)
      · exact (mul_le_mul_of_nonpos_right xl yn).trans ((mul_le_mul_of_nonneg_left yu ap).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
      · exact (mul_le_mul_of_nonpos_right xl yn).trans
          ((mul_le_mul_of_nonpos_left yl (le_of_not_ge ap)).trans
            ((le_max_left _ _).trans (le_max_left _ _)))

def Box.regular (a : Box) : Prop := a.hi<0 ∨ 0<a.lo
instance (a : Box) : Decidable a.regular := inferInstanceAs (Decidable (_<0 ∨ 0<_))

theorem Box.ne_zero_of_regular {a : Box} {x : ℝ} (h : a.mem x) (nz : a.regular) : x≠0 := by
  rcases nz with hi | lo
  · exact (h.2.trans_lt (by exact_mod_cast hi)).ne
  · exact ((show (0:ℝ)<(a.lo:ℝ) by exact_mod_cast lo).trans_le h.1).ne'

def Box.inv (a : Box) : Box := Box.round ⟨a.hi⁻¹,a.lo⁻¹⟩

theorem Box.inv_mem {a : Box} {x : ℝ} (h : a.mem x) (nz : a.regular) :
    a.inv.mem x⁻¹ := by
  apply Box.round_mem
  unfold Box.mem
  simp only [Rat.cast_inv]
  rcases nz with hi | lo
  · have hhi : (a.hi:ℝ)<0 := by exact_mod_cast hi
    exact ⟨inv_antitoneOn_Iio (h.2.trans_lt hhi) hhi h.2,
      inv_antitoneOn_Iio (h.1.trans_lt (h.2.trans_lt hhi)) (h.2.trans_lt hhi) h.1⟩
  · have hlo : 0<(a.lo:ℝ) := by exact_mod_cast lo
    exact ⟨inv_anti₀ (hlo.trans_le h.1) h.2,inv_anti₀ hlo h.1⟩

/-- A failed reciprocal propagates unknown, never a false sign. -/
def Inv (a : Option Box) : Option Box :=
  a.bind fun b => if b.regular then some b.inv else none

def Covers (a : Option Box) (x : ℝ) : Prop :=
  match a with
  | none => True
  | some b => b.mem x

theorem inv_sound {a : Option Box} {x : ℝ} (h : Covers a x) :
    Covers (Inv a) x⁻¹ := by
  cases a with
  | none => exact True.intro
  | some b =>
    by_cases e : b.regular
    · simpa [Inv,Covers,e] using (Box.inv_mem (by exact h) e)
    · simp [Inv,Covers,e]


def Lift₂ (f : Box→Box→Box) (a b : Option Box) : Option Box :=
  a.bind fun x => b.map (f x)

def InstrRange : Type := Nat → Option Box

/-- Registers are numbered in order of emission. -/
inductive Instr where
  | c (x : ℚ)
  | add (x y : ℕ)
  | neg (x : ℕ)
  | mul (x y : ℕ)
  | inv (x : ℕ)
deriving Inhabited, DecidableEq

def Instr.bounds (s : InstrRange) : Instr → Option Box
  | .c q => some (Box.singleton q).round
  | .add i j => Lift₂ Box.add (s i) (s j)
  | .neg i => (s i).map Box.neg
  | .mul i j => Lift₂ Box.mul (s i) (s j)
  | .inv i => Inv (s i)

noncomputable def Instr.eval (s : Nat→ℝ) : Instr → ℝ
  | .c q => (q:ℝ)
  | .add i j => s i+s j
  | .neg i => -s i
  | .mul i j => s i*s j
  | .inv i => (s i)⁻¹

theorem Instr.sound (i : Instr) {s : InstrRange} {v : Nat → ℝ}
    (h : ∀ n, Covers (s n) (v n)) : Covers (i.bounds s) (i.eval v) := by
  cases i with
  | c q => exact Box.round_mem (Box.singleton_mem q)
  | inv j => exact inv_sound (h j)
  | neg j =>
    have e := h j
    cases hj : s j with
    | none => simp [Instr.bounds,Covers,hj]
    | some x =>
      rw [hj] at e
      simpa [Instr.bounds,Covers,Instr.eval,hj] using Box.neg_mem (by exact e)
  | add i j =>
    have hp := h i; have hq := h j
    cases hpi : s i <;> cases hqj : s j <;> simp [Instr.bounds,Covers,Lift₂,hpi,hqj]
    rw [hpi] at hp; rw [hqj] at hq
    exact Box.add_mem (by exact hp) (by exact hq)
  | mul i j =>
    have hp := h i; have hq := h j
    cases hpi : s i <;> cases hqj : s j <;> simp [Instr.bounds,Covers,Lift₂,hpi,hqj]
    rw [hpi] at hp; rw [hqj] at hq
    exact Box.mul_mem (by exact hp) (by exact hq)

/-- The same instruction list is used for real evaluation and for exact
outward enclosure; unresolved registers have the value 'unknown'. -/
def runBounds : List Instr → Array (Option Box) → Array (Option Box)
  | [], s => s
  | i::tail,s => runBounds tail (s.push (i.bounds fun k => s[k]?.getD none))

noncomputable def runReal : List Instr → Array ℝ → Array ℝ
  | [],s => s
  | i::tail,s => runReal tail (s.push (i.eval fun k => s[k]?.getD 0))

def arrayCovers (sb : Array (Option Box)) (sr : Array ℝ) : Prop :=
  sb.size=sr.size ∧ ∀ k : ℕ, Covers (sb[k]?.getD none) (sr[k]?.getD 0)

theorem array_push {b : Option Box} {r : ℝ} {s : Array (Option Box)} {v : Array ℝ}
    (hs : arrayCovers s v) (hr : Covers b r) : arrayCovers (s.push b) (v.push r) := by
  refine ⟨by simpa only [Array.size_push] using congrArg (·+1) hs.1,?_⟩
  intro k
  rw [Array.getElem?_push,Array.getElem?_push,← hs.1]
  split
  · exact hr
  · exact hs.2 k

/-- A closed rational output enclosure is a kernel-verifiable statement
about the corresponding real circuit, for every input in its guard box. -/
theorem run_sound (p : List Instr) {s : Array (Option Box)} {v : Array ℝ}
    (hs : arrayCovers s v) : arrayCovers (runBounds p s) (runReal p v) := by
  induction p generalizing s v with
  | nil => exact hs
  | cons i tail ih => exact ih (array_push hs (i.sound hs.2))

/-- All regularly enclosed real inputs to reciprocal gates are nonzero. -/
theorem inv_live {s : Option Box} {x : ℝ} (hx : Covers s x) (hb : (Inv s).isSome=true) :
    x≠0 := by
  cases s with
  | none => simp [Inv] at hb
  | some b =>
    by_cases q : b.regular
    · exact Box.ne_zero_of_regular hx q
    · simp [Inv,q] at hb

end RKResearch.Certified.Graded.DualMoment11.RealInterval

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.run_sound
