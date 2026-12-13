module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockRadicalOps
import Mathlib.Tactic.Ring

@[expose] public section

/-! A nonnegative envelope for the four signed integer
coordinates, with weight two for either radical. This is
not the discriminant norm, and does not evaluate any atom. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace.QuadraticDoubleZ4

def weightedAbs (p : QuadraticDoubleZ4) : ℕ :=
  p.r.natAbs+2*p.s.natAbs+2*p.t.natAbs+4*p.v.natAbs

theorem weightedAbs_ofInt (k : ℤ) : (ofInt k).weightedAbs=k.natAbs := by
  simp only [ofInt,weightedAbs,Int.natAbs_zero,mul_zero,add_zero]

theorem weightedAbs_real_le (p : QuadraticDoubleZ4) : p.r.natAbs≤p.weightedAbs :=
  ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem weightedAbs_scale (k : ℤ) (p : QuadraticDoubleZ4) :
    (p.scale k).weightedAbs=k.natAbs*p.weightedAbs := by
  simp only [weightedAbs,scale,Int.natAbs_mul]
  ring

theorem weightedAbs_add (p q : QuadraticDoubleZ4) :
    (p.add q).weightedAbs≤p.weightedAbs+q.weightedAbs := by
  calc
    _≤(p.r.natAbs+q.r.natAbs)+2*(p.s.natAbs+q.s.natAbs)+
      2*(p.t.natAbs+q.t.natAbs)+4*(p.v.natAbs+q.v.natAbs) :=
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add (Int.natAbs_add_le p.r q.r) (Nat.mul_le_mul_left 2 (Int.natAbs_add_le p.s q.s)))
          (Nat.mul_le_mul_left 2 (Int.natAbs_add_le p.t q.t)))
        (Nat.mul_le_mul_left 4 (Int.natAbs_add_le p.v q.v))
    _=_ := by
      unfold weightedAbs
      ring

private theorem double_bound_abs_three (a b c : ℤ) :
    (a+b+c).natAbs≤a.natAbs+b.natAbs+c.natAbs :=
  (Int.natAbs_add_le (a+b) c).trans (Nat.add_le_add_right (Int.natAbs_add_le a b) c.natAbs)

private theorem double_bound_abs_four (a b c d : ℤ) :
    (a+b+c+d).natAbs≤a.natAbs+b.natAbs+c.natAbs+d.natAbs :=
  (Int.natAbs_add_le (a+b+c) d).trans (Nat.add_le_add_right (double_bound_abs_three a b c) d.natAbs)

private theorem double_bound_abs_scaled (a b c d : ℤ) (k : ℕ) :
    (a+b+(k:ℤ)*(c+d)).natAbs≤a.natAbs+b.natAbs+k*(c.natAbs+d.natAbs) := by
  apply (double_bound_abs_three a b ((k:ℤ)*(c+d))).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left k (Int.natAbs_add_le c d)) _

/-- The envelope is submultiplicative: a square folding to 2
or 3 costs at most the corresponding weight 2². The last
equality displays the nonnegative slack of all paired folds. -/
theorem weightedAbs_mul (p q : QuadraticDoubleZ4) :
    (p.mul q).weightedAbs≤p.weightedAbs*q.weightedAbs := by
  let r : ℕ := p.r.natAbs*q.r.natAbs+2*p.s.natAbs*q.s.natAbs+
    3*p.t.natAbs*q.t.natAbs+6*p.v.natAbs*q.v.natAbs
  let s : ℕ := p.r.natAbs*q.s.natAbs+p.s.natAbs*q.r.natAbs+
    3*(p.t.natAbs*q.v.natAbs+p.v.natAbs*q.t.natAbs)
  let t : ℕ := p.r.natAbs*q.t.natAbs+p.t.natAbs*q.r.natAbs+
    2*(p.s.natAbs*q.v.natAbs+p.v.natAbs*q.s.natAbs)
  let v : ℕ := p.r.natAbs*q.v.natAbs+p.v.natAbs*q.r.natAbs+
    p.s.natAbs*q.t.natAbs+p.t.natAbs*q.s.natAbs
  have h2 : (2 : ℤ).natAbs = 2 := rfl
  have h3 : (3 : ℤ).natAbs = 3 := rfl
  have h6 : (6 : ℤ).natAbs = 6 := rfl
  have cast2 : ((2 : ℕ) : ℤ) = 2 := rfl
  have cast3 : ((3 : ℕ) : ℤ) = 3 := rfl
  have hr : (p.mul q).r.natAbs≤r := by
    simpa only [mul,r,Int.natAbs_mul,h2,h3,h6] using
      double_bound_abs_four (p.r*q.r) (2*p.s*q.s) (3*p.t*q.t) (6*p.v*q.v)
  have hs : (p.mul q).s.natAbs≤s := by
    simpa only [mul,s,Int.natAbs_mul,cast3] using
      double_bound_abs_scaled (p.r*q.s) (p.s*q.r) (p.t*q.v) (p.v*q.t) 3
  have ht : (p.mul q).t.natAbs≤t := by
    simpa only [mul,t,Int.natAbs_mul,cast2] using
      double_bound_abs_scaled (p.r*q.t) (p.t*q.r) (p.s*q.v) (p.v*q.s) 2
  have hv : (p.mul q).v.natAbs≤v := by
    simpa only [mul,v,Int.natAbs_mul] using
      double_bound_abs_four (p.r*q.v) (p.v*q.r) (p.s*q.t) (p.t*q.s)
  let slack : ℕ :=
    2*p.s.natAbs*q.s.natAbs+p.t.natAbs*q.t.natAbs+10*p.v.natAbs*q.v.natAbs+
    2*(p.t.natAbs*q.v.natAbs+p.v.natAbs*q.t.natAbs)+
    4*(p.s.natAbs*q.v.natAbs+p.v.natAbs*q.s.natAbs)
  calc
    _≤r+2*s+2*t+4*v :=
      Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hr (Nat.mul_le_mul_left 2 hs)) (Nat.mul_le_mul_left 2 ht))
        (Nat.mul_le_mul_left 4 hv)
    _≤r+2*s+2*t+4*v+slack := Nat.le_add_right _ _
    _=_ := by
      dsimp only [r,s,t,v,slack,weightedAbs]
      ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace.QuadraticDoubleZ4
