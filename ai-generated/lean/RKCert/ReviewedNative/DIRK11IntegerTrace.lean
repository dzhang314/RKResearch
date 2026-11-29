module

public import RKCert.ReviewedNative.DIRK11RealIntervals

@[expose] public section

/-! Proof-carrying fixed integer interval replay. A gate supplies a
candidate enclosure and is checked using only integer inequalities.
The checks do not run rational normalization or an external solver. -/
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace

structure Box where
  lo : ℤ
  hi : ℤ
deriving Inhabited, DecidableEq

def scale : ℤ := 10^86
private theorem positive : (0:ℝ)<(scale:ℝ) := by norm_num [scale]

def Box.covers (b : Box) (x : ℝ) : Prop :=
  (b.lo:ℝ)≤x*(scale:ℝ) ∧ x*(scale:ℝ)≤(b.hi:ℝ)

def enclosure (a b c : Box) : Prop :=
  c.lo*scale ≤ a.lo*b.lo ∧ a.lo*b.lo ≤ c.hi*scale ∧
  c.lo*scale ≤ a.lo*b.hi ∧ a.lo*b.hi ≤ c.hi*scale ∧
  c.lo*scale ≤ a.hi*b.lo ∧ a.hi*b.lo ≤ c.hi*scale ∧
  c.lo*scale ≤ a.hi*b.hi ∧ a.hi*b.hi ≤ c.hi*scale

instance (a b c : Box) : Decidable (enclosure a b c) := by unfold enclosure; infer_instance

theorem mul_sound {a b c : Box} {x y : ℝ} (hx : a.covers x) (hy : b.covers y)
    (h : enclosure a b c) : c.covers (x*y) := by
  rcases hx with ⟨xl,xu⟩
  rcases hy with ⟨yl,yu⟩
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  have e : (x*y*(scale:ℝ))*(scale:ℝ)=(x*(scale:ℝ))*(y*(scale:ℝ)) := by ring
  unfold Box.covers
  constructor <;> apply (mul_le_mul_iff_of_pos_right positive).mp <;> rw [e]
  · by_cases yp : (0:ℝ) ≤ y*(scale:ℝ)
    · by_cases ap : (0:ℝ) ≤ a.lo
      · exact (by exact_mod_cast h1 : (c.lo:ℝ)*(scale:ℝ) ≤ (a.lo:ℝ)*(b.lo:ℝ)).trans
          ((mul_le_mul_of_nonneg_left yl ap).trans (mul_le_mul_of_nonneg_right xl yp))
      · exact (by exact_mod_cast h3 : (c.lo:ℝ)*(scale:ℝ) ≤ (a.lo:ℝ)*(b.hi:ℝ)).trans
          ((mul_le_mul_of_nonpos_left yu (le_of_not_ge ap)).trans (mul_le_mul_of_nonneg_right xl yp))
    · have yn := le_of_not_ge yp
      by_cases ap : (0:ℝ) ≤ a.hi
      · exact (by exact_mod_cast h5 : (c.lo:ℝ)*(scale:ℝ) ≤ (a.hi:ℝ)*(b.lo:ℝ)).trans
          ((mul_le_mul_of_nonneg_left yl ap).trans (mul_le_mul_of_nonpos_right xu yn))
      · exact (by exact_mod_cast h7 : (c.lo:ℝ)*(scale:ℝ) ≤ (a.hi:ℝ)*(b.hi:ℝ)).trans
          ((mul_le_mul_of_nonpos_left yu (le_of_not_ge ap)).trans (mul_le_mul_of_nonpos_right xu yn))
  · by_cases yp : (0:ℝ) ≤ y*(scale:ℝ)
    · by_cases ap : (0:ℝ) ≤ a.hi
      · exact (mul_le_mul_of_nonneg_right xu yp).trans ((mul_le_mul_of_nonneg_left yu ap).trans
          (by exact_mod_cast h8))
      · exact (mul_le_mul_of_nonneg_right xu yp).trans
          ((mul_le_mul_of_nonpos_left yl (le_of_not_ge ap)).trans (by exact_mod_cast h6))
    · have yn := le_of_not_ge yp
      by_cases ap : (0:ℝ) ≤ a.lo
      · exact (mul_le_mul_of_nonpos_right xl yn).trans ((mul_le_mul_of_nonneg_left yu ap).trans
          (by exact_mod_cast h4))
      · exact (mul_le_mul_of_nonpos_right xl yn).trans
          ((mul_le_mul_of_nonpos_left yl (le_of_not_ge ap)).trans (by exact_mod_cast h2))

def reciprocal (a c : Box) : Prop :=
  (0<a.lo ∧ c.lo*a.hi≤scale*scale ∧ scale*scale≤c.hi*a.lo) ∨
  (a.hi<0 ∧ scale*scale≤c.lo*a.hi ∧ c.hi*a.lo≤scale*scale)

instance (a c : Box) : Decidable (reciprocal a c) := by unfold reciprocal; infer_instance

theorem inv_sound {a c : Box} {x : ℝ} (hx : a.covers x)
    (h : reciprocal a c) : c.covers x⁻¹ ∧ x≠0 := by
  rcases hx with ⟨hl,hu⟩
  have hxr : x⁻¹*(scale:ℝ)=(scale:ℝ)*(scale:ℝ)/(x*(scale:ℝ)) := by
    by_cases e : x=0
    · simp [e]
    · field_simp [e,positive.ne']
  rcases h with ⟨p,l,u⟩ | ⟨p,l,u⟩
  · have hp : (0:ℝ)<(a.lo:ℝ) := by exact_mod_cast p
    have hm := hp.trans_le hl
    have hn := hm.trans_le hu
    have H : (a.hi:ℝ)≠0 := hn.ne'
    have L : (a.lo:ℝ)≠0 := hp.ne'
    refine ⟨⟨?_,?_⟩,fun e => hm.ne' (by rw [e,zero_mul])⟩
    · rw [hxr]
      calc
        _ ≤ (scale:ℝ)*(scale:ℝ)/(a.hi:ℝ) := (le_div_iff₀ hn).mpr (by exact_mod_cast l)
        _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg positive.le positive.le) hm hu
    · rw [hxr]
      calc
        _ ≤ (scale:ℝ)*(scale:ℝ)/(a.lo:ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg positive.le positive.le) hp hl
        _ ≤ _ := (div_le_iff₀ hp).mpr (by exact_mod_cast u)
  · have hp : (a.hi:ℝ)<0 := by exact_mod_cast p
    have hm := hu.trans_lt hp
    have hn := hl.trans_lt hm
    refine ⟨⟨?_,?_⟩,fun e => hm.ne (by rw [e,zero_mul])⟩
    · rw [hxr]
      calc
        _ ≤ (scale:ℝ)*(scale:ℝ)/(a.hi:ℝ) := (le_div_iff_of_neg hp).mpr (by exact_mod_cast l)
        _ ≤ _ := by
          rw [div_eq_mul_inv,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_antitoneOn_Iio hm hp hu) (mul_nonneg positive.le positive.le)
    · rw [hxr]
      calc
        _ ≤ (scale:ℝ)*(scale:ℝ)/(a.lo:ℝ) := by
          rw [div_eq_mul_inv,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_antitoneOn_Iio hn hm hl) (mul_nonneg positive.le positive.le)
        _ ≤ _ := (div_le_iff_of_neg hn).mpr (by exact_mod_cast u)

inductive Op where
  | c (n d : ℤ)
  | add (i j : ℕ)
  | neg (i : ℕ)
  | mul (i j : ℕ)
  | inv (i : ℕ)

def Op.ok (s : ℕ→Box) (b : Box) : Op→Prop
  | .c n d => 0<d ∧ b.lo*d≤n*scale ∧ n*scale≤b.hi*d
  | .add i j => b.lo≤(s i).lo+(s j).lo ∧ (s i).hi+(s j).hi≤b.hi
  | .neg i => b.lo≤-(s i).hi ∧ -(s i).lo≤b.hi
  | .mul i j => enclosure (s i) (s j) b
  | .inv i => reciprocal (s i) b

instance (s : ℕ→Box) (b : Box) (o : Op) : Decidable (o.ok s b) := by
  cases o <;> unfold Op.ok <;> infer_instance

noncomputable def Op.value (s : ℕ→ℝ) : Op→ℝ
  | .c n d => (n:ℝ)/(d:ℝ)
  | .add i j => s i+s j
  | .neg i => -s i
  | .mul i j => s i*s j
  | .inv i => (s i)⁻¹

theorem Op.sound {s : ℕ→Box} {r : ℕ→ℝ} {b : Box} (o : Op)
    (hs : ∀ k, (s k).covers (r k)) (h : o.ok s b) : b.covers (o.value r) := by
  cases o with
  | c n d =>
    rcases h with ⟨p,l,u⟩
    have pos : (0:ℝ)<(d:ℝ) := by exact_mod_cast p
    unfold Op.value Box.covers
    rw [div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ pos).mpr (by exact_mod_cast l),(div_le_iff₀ pos).mpr (by exact_mod_cast u)⟩
  | add i j =>
    obtain ⟨l,u⟩ := h
    have hl : (b.lo:ℝ)≤((s i).lo:ℝ)+((s j).lo:ℝ) := by exact_mod_cast l
    have hu : (((s i).hi:ℤ):ℝ)+((s j).hi:ℝ)≤(b.hi:ℝ) := by exact_mod_cast u
    unfold Op.value Box.covers
    rw [add_mul]
    exact ⟨hl.trans (add_le_add (hs i).1 (hs j).1),(add_le_add (hs i).2 (hs j).2).trans hu⟩
  | neg i =>
    obtain ⟨l,u⟩ := h
    have hl : (b.lo:ℝ)≤-((s i).hi:ℝ) := by exact_mod_cast l
    have hu : -((s i).lo:ℝ)≤(b.hi:ℝ) := by exact_mod_cast u
    unfold Op.value Box.covers
    rw [neg_mul]
    exact ⟨hl.trans (neg_le_neg (hs i).2),(neg_le_neg (hs i).1).trans hu⟩
  | mul i j => exact mul_sound (hs i) (hs j) h
  | inv i => exact (inv_sound (hs i) h).1

def boxes : List (Op×Box) → Array Box → Array Box
  | [],s => s
  | (_,b)::tail,s => boxes tail (s.push b)

def valid : List (Op×Box) → Array Box → Prop
  | [],_ => True
  | (o,b)::tail,s => o.ok (fun j => s[j]?.getD ⟨0,0⟩) b ∧ valid tail (s.push b)
instance (p : List (Op×Box)) (s : Array Box) : Decidable (valid p s) := by
  induction p generalizing s with
  | nil => exact isTrue True.intro
  | cons i tail ih =>
    letI := ih (s.push i.2)
    exact inferInstanceAs (Decidable (_ ∧ valid tail (s.push i.2)))

noncomputable def values : List (Op×Box) → Array ℝ → Array ℝ
  | [],s => s
  | (o,_)::tail,s => values tail (s.push (o.value fun j => s[j]?.getD 0))

def Covers (s : Array Box) (r : Array ℝ) : Prop :=
  s.size=r.size ∧ ∀ j : ℕ, (s[j]?.getD (⟨0,0⟩:Box)).covers (r[j]?.getD 0)

theorem closed_sound (p : List (Op×Box)) {s : Array Box} {r : Array ℝ}
    (h : valid p s) (e : Covers s r) : Covers (boxes p s) (values p r) := by
  induction p generalizing s r with
  | nil => exact e
  | cons i tail ih =>
    obtain ⟨o,b⟩ := i
    obtain ⟨h0,h1⟩ := h
    apply ih h1
    have hs : b.covers (o.value fun j => r[j]?.getD 0) := o.sound e.2 h0
    refine ⟨by simpa only [Array.size_push] using congrArg (·+1) e.1,?_⟩
    intro k
    rw [Array.getElem?_push,Array.getElem?_push,←e.1]
    split
    · exact hs
    · exact e.2 k

/-- Direct single-gate certificate. This version avoids unfolding a
large prefix array when the generator already supplies actual operands. -/
theorem const_exact {b : Box} {n d : ℤ}
    (h : 0<d ∧ b.lo*d≤n*scale ∧ n*scale≤b.hi*d) :
    b.covers ((n:ℝ)/(d:ℝ)) := by
  rcases h with ⟨p,l,u⟩
  have pos : (0:ℝ)<(d:ℝ) := by exact_mod_cast p
  unfold Box.covers
  rw [div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ pos).mpr (by exact_mod_cast l),(div_le_iff₀ pos).mpr (by exact_mod_cast u)⟩

theorem add_exact {a b c : Box} {x y : ℝ} (hx : a.covers x) (hy : b.covers y)
    (h : c.lo≤a.lo+b.lo ∧ a.hi+b.hi≤c.hi) : c.covers (x+y) := by
  have l : (c.lo:ℝ)≤(a.lo:ℝ)+(b.lo:ℝ) := by exact_mod_cast h.1
  have u : (a.hi:ℝ)+(b.hi:ℝ)≤(c.hi:ℝ) := by exact_mod_cast h.2
  unfold Box.covers
  rw [add_mul]
  exact ⟨l.trans (add_le_add hx.1 hy.1),(add_le_add hx.2 hy.2).trans u⟩

theorem neg_exact {a c : Box} {x : ℝ} (hx : a.covers x)
    (h : c.lo≤-a.hi ∧ -a.lo≤c.hi) : c.covers (-x) := by
  have l : (c.lo:ℝ)≤-(a.hi:ℝ) := by exact_mod_cast h.1
  have u : -(a.lo:ℝ)≤(c.hi:ℝ) := by exact_mod_cast h.2
  unfold Box.covers
  rw [neg_mul]
  exact ⟨l.trans (neg_le_neg hx.2),(neg_le_neg hx.1).trans u⟩

theorem inv_exact {a c : Box} {x : ℝ} (hx : a.covers x)
    (h : reciprocal a c) : c.covers x⁻¹ := (inv_sound hx h).1

/-- Range guards from the checked fixed-point enclosure. -/
theorem positive_of_box {b : Box} {x : ℝ} (h : b.covers x) (p : 0<b.lo) : 0<x := by
  have hs := (show (0:ℝ)<(b.lo:ℝ) by exact_mod_cast p).trans_le h.1
  exact pos_of_mul_pos_left hs positive.le

theorem negative_of_box {b : Box} {x : ℝ} (h : b.covers x) (p : b.hi<0) : x<0 := by
  have hs := h.2.trans_lt (show (b.hi:ℝ)<0 by exact_mod_cast p)
  exact neg_of_mul_neg_left hs positive.le

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.closed_sound
