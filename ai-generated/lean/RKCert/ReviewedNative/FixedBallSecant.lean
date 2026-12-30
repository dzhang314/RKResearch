module
public import RKCert.ReviewedNative.RationalBallContraction
import Mathlib.Data.Rat.Floor

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant
open scoped BigOperators Matrix

/-- Fixed-point balls at scale 10^40. Intermediate rationals are rounded
outwards after multiplication, so denominators do not accumulate. -/
structure FixedBall where
  c : ℤ
  r : ℤ
deriving DecidableEq

namespace FixedBall
def scaleNat : ℕ := 10^40
def scale : ℚ := scaleNat
theorem scale_pos : 0 < scale := by unfold scale scaleNat; positivity

def toBall (a : FixedBall) : Ball := ⟨(a.c:ℚ)/scale,(a.r:ℚ)/scale⟩
def enclose (a : Ball) : FixedBall :=
  ⟨⌊a.center*scale⌋,⌈a.radius*scale⌉+1⟩
def add (a b : FixedBall) : FixedBall := ⟨a.c+b.c,a.r+b.r⟩
def neg (a : FixedBall) : FixedBall := ⟨-a.c,a.r⟩
def mul (a b : FixedBall) : FixedBall :=
  ⟨(a.c*b.c)/(scaleNat:ℤ),
    -(-( |a.c| * b.r + |b.c| * a.r + a.r*b.r)/(scaleNat:ℤ))+1⟩

/-- Only integer multiplication and Euclidean division in the hot loop. -/
theorem mul_eq_enclose (a b : FixedBall) :
    a.mul b=enclose (a.toBall.mul b.toBall) := by
  have hp := scale_pos
  have Hc : (a.toBall.mul b.toBall).center*scale =
      ((a.c*b.c:ℤ):ℚ)/(scaleNat:ℚ) := by
    simp only [toBall,Ball.mul,Int.cast_mul,←show (scaleNat:ℚ)=scale from rfl]
    field_simp
  have Hr : (a.toBall.mul b.toBall).radius*scale =
      ((|a.c| * b.r+|b.c| * a.r+a.r*b.r:ℤ):ℚ)/(scaleNat:ℚ) := by
    simp only [toBall,Ball.mul,abs_div,Int.cast_abs,Int.cast_mul,Int.cast_add,
      ←show (scaleNat:ℚ)=scale from rfl]
    rw [abs_of_pos (show (0:ℚ)<(scaleNat:ℚ) from hp)]
    field_simp
  simp only [mul,enclose,Hc,Hr,Rat.floor_intCast_div_natCast,Rat.ceil_intCast_div_natCast]

def point (a : ℚ) : FixedBall := enclose (Ball.point a)
def mag (a : FixedBall) : ℚ := a.toBall.mag

theorem enclose_sound {a : Ball} {x : ℝ} (hx : a.Contains x) :
    (enclose a).toBall.Contains x := by
  have hp : (0:ℝ)<(scale:ℝ) := by exact_mod_cast scale_pos
  have h₀ : ((⌊a.center*scale⌋:ℤ):ℝ) ≤ (a.center:ℝ)*(scale:ℝ) := by
    exact_mod_cast Int.floor_le (a.center*scale)
  have h₁ : (a.center:ℝ)*(scale:ℝ) < ((⌊a.center*scale⌋:ℤ):ℝ)+1 := by
    exact_mod_cast Int.lt_floor_add_one (a.center*scale)
  have h₂ : (a.radius:ℝ)*(scale:ℝ) ≤ ((⌈a.radius*scale⌉:ℤ):ℝ) := by
    exact_mod_cast Int.le_ceil (a.radius*scale)
  have ha : (((⌊a.center*scale⌋:ℤ):ℝ)/scale)≤(a.center:ℝ) :=
    (div_le_iff₀ hp).mpr h₀
  have hb : (a.center:ℝ) ≤ (((⌊a.center*scale⌋:ℤ):ℝ)+1)/scale :=
    (le_div_iff₀ hp).mpr h₁.le
  have hc : (a.radius:ℝ) ≤ ((⌈a.radius*scale⌉:ℤ):ℝ)/scale :=
    (le_div_iff₀ hp).mpr h₂
  unfold Ball.Contains at hx ⊢
  simp only [enclose,toBall,Rat.cast_div,Rat.cast_add,Rat.cast_intCast,Rat.cast_one,Int.cast_add,Int.cast_one]
  calc
    _ ≤ |x-a.center| + |(a.center:ℝ)-((⌊a.center*scale⌋:ℤ):ℝ)/scale| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha), add_div] at *
      push_cast
      linarith

theorem add_sound {a b : FixedBall} {x y : ℝ}
    (hx : a.toBall.Contains x) (hy : b.toBall.Contains y) :
    (a.add b).toBall.Contains (x+y) := by
  have he : (a.add b).toBall=a.toBall.add b.toBall := by
    simp only [add,toBall,Ball.add,Int.cast_add,add_div]
  rw [he]
  exact Ball.add_contains hx hy

theorem neg_sound {a : FixedBall} {x : ℝ} (hx : a.toBall.Contains x) :
    a.neg.toBall.Contains (-x) := by
  have he : a.neg.toBall=a.toBall.neg := by
    simp only [neg,toBall,Ball.neg,Int.cast_neg,neg_div]
  rw [he]
  exact Ball.neg_contains hx

theorem mul_sound {a b : FixedBall} {x y : ℝ}
    (hx : a.toBall.Contains x) (hy : b.toBall.Contains y) :
    (a.mul b).toBall.Contains (x*y) :=
  by rw [mul_eq_enclose]; exact enclose_sound (Ball.mul_contains hx hy)

theorem point_sound (q : ℚ) : (point q).toBall.Contains (q:ℝ) :=
  enclose_sound (Ball.point_contains q)

end FixedBall

namespace Expr
variable {n : ℕ}
structure FixedJet (n : ℕ) where
  value : FixedBall
  slopes : Vector FixedBall n

/-- Eager vector of slopes at every node; each node is evaluated once. -/
def fixedJet (box : Fin n→FixedBall) : Expr n→FixedJet n
  | .const a => ⟨.point a,Vector.ofFn fun _=>.point 0⟩
  | .var i => ⟨box i,Vector.ofFn fun j=>.point (if i=j then 1 else 0)⟩
  | .add f g =>
    let a:=fixedJet box f; let b:=fixedJet box g
    ⟨a.value.add b.value,Vector.zipWith FixedBall.add a.slopes b.slopes⟩
  | .neg f =>
    let a:=fixedJet box f
    ⟨a.value.neg,a.slopes.map FixedBall.neg⟩
  | .mul f g =>
    let a:=fixedJet box f; let b:=fixedJet box g
    ⟨a.value.mul b.value,Vector.zipWith (fun da db=>
      (a.value.mul db).add (da.mul b.value)) a.slopes b.slopes⟩

theorem fixedValue_sound (box : Fin n→FixedBall) (x : Fin n→ℝ)
    (hx : ∀ i,(box i).toBall.Contains (x i)) (f : Expr n) :
    (fixedJet box f).value.toBall.Contains (eval x f) := by
  induction f with
  | const a => exact FixedBall.point_sound a
  | var i => exact hx i
  | add f g hf hg => exact FixedBall.add_sound hf hg
  | neg f hf => exact FixedBall.neg_sound hf
  | mul f g hf hg => exact FixedBall.mul_sound hf hg

theorem fixedSecant_sound (box : Fin n→FixedBall) (x y : Fin n→ℝ)
    (hx : ∀ i,(box i).toBall.Contains (x i)) (hy : ∀ i,(box i).toBall.Contains (y i))
    (f : Expr n) (i : Fin n) :
    (fixedJet box f).slopes[i.val].toBall.Contains (secant x y f i) := by
  induction f with
  | const a => simpa [fixedJet,secant] using FixedBall.point_sound 0
  | var j => by_cases h : j=i
             · simpa [fixedJet,secant,h] using FixedBall.point_sound 1
             · simpa [fixedJet,secant,h] using FixedBall.point_sound 0
  | add f g hf hg => simpa only [fixedJet,Vector.getElem_zipWith,secant] using FixedBall.add_sound hf hg
  | neg f hf => simpa only [fixedJet,Vector.getElem_map,secant] using FixedBall.neg_sound hf
  | mul f g hf hg =>
    simpa only [fixedJet,Vector.getElem_zipWith,secant] using
      FixedBall.add_sound (FixedBall.mul_sound (fixedValue_sound box x hx f) hg)
        (FixedBall.mul_sound hf (fixedValue_sound box y hy g))
end Expr
end RKResearch.Certified.RationalBallSecant
