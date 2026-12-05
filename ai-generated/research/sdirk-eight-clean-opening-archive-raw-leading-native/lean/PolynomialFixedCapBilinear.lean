module

public import RKCert.ReviewedNative.PolynomialFixedCapRead
public import RKCert.ReviewedNative.SDIRK8RegularBilinearRows

@[expose] public section

/-! Fixed coefficient reads of the same clock shifts, determinants,
bilinear polarization and exterior columns used by the original
cut proof. The cap labels need not be actual degrees. -/
namespace RKResearch.Certified.PolynomialCapRead
open Polynomial SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open Graded.DepthNine.RegularClock

variable {R : Type*} [CommRing R]

def NineAtCap (m : NineCells R[X]) (d : ℕ) (n : NineCells R) : Prop :=
  ∀ i j,AtCap (m i j) d (n i j)

def TwoAtCap (m : Two R[X]) (d : ℕ) (n : Two R) : Prop :=
  ∀ i j,AtCap (m i j) d (n i j)

def BiAtCap (p : Bi R[X]) (d : ℕ) (q : Bi R) : Prop :=
  AtCap p.zz d q.zz ∧ AtCap p.xz d q.xz ∧
  AtCap p.zx d q.zx ∧ AtCap p.xx d q.xx

def ColAtCap (p : Segre.Col R[X]) (d : ℕ) (q : Segre.Col R) : Prop :=
  AtCap p.a d q.a ∧ AtCap p.b d q.b ∧ AtCap p.c d q.c

theorem shifted_read {m : NineCells R[X]} {n : NineCells R} {d : ℕ}
    (h : NineAtCap m d n) (a b : R) :
    TwoAtCap (shifted m (C a) (C b)) d (shifted n a b) := by
  intro i j
  cases i <;> cases j
  · exact h 0 0
  · exact sub (h 0 1) (const_mul a (h 0 2))
  · exact sub (h 1 0) (const_mul b (h 2 0))
  · have t : AtCap (C a*C b*m 2 2) d (a*b*n 2 2) := by
      simpa only [map_mul] using const_mul (a*b) (h 2 2)
    exact add (sub (sub (h 1 1) (const_mul a (h 1 2)))
      (const_mul b (h 2 1))) t

theorem detTwo_read {m : Two R[X]} {n : Two R} {d : ℕ}
    (h : TwoAtCap m d n) : AtCap (detTwo m) (d+d) (detTwo n) :=
  sub (mul (h false false) (h true true)) (mul (h false true) (h true false))

theorem polar_read {m t : Two R[X]} {n s : Two R} {d : ℕ}
    (h : TwoAtCap m d n) (k : TwoAtCap t d s) :
    AtCap (polar m t) (d+d) (polar n s) :=
  sub (sub (add (mul (h false false) (k true true)) (mul (k false false) (h true true)))
    (mul (h false true) (k true false))) (mul (k false true) (h true false))

theorem corners_read (f : R[X]→R[X]→R[X]) (g : R→R→R) (d : ℕ)
    (h : ∀ a b,AtCap (f (C a) (C b)) d (g a b)) :
    BiAtCap (corners f) d (corners g) := by
  have h00 : AtCap (f 0 0) d (g 0 0) := by
    simpa only [map_zero] using h 0 0
  have h10 : AtCap (f 1 0) d (g 1 0) := by
    simpa only [map_one,map_zero] using h 1 0
  have h01 : AtCap (f 0 1) d (g 0 1) := by
    simpa only [map_one,map_zero] using h 0 1
  have h11 : AtCap (f 1 1) d (g 1 1) := by
    simpa only [map_one] using h 1 1
  exact ⟨h00,sub h10 h00,sub h01 h00,add (sub (sub h11 h10) h01) h00⟩

theorem strictForm_read {m : NineCells R[X]} {n : NineCells R} {d : ℕ}
    (h : NineAtCap m d n) : BiAtCap (strictForm m) (d+d) (strictForm n) := by
  unfold strictForm
  apply corners_read
  intro a b
  exact detTwo_read (shifted_read h a b)

theorem mixedForm_read {m t : NineCells R[X]} {n s : NineCells R} {d : ℕ}
    (h : NineAtCap m d n) (k : NineAtCap t d s) :
    BiAtCap (mixedForm m t) (d+d) (mixedForm n s) := by
  unfold mixedForm
  apply corners_read
  intro a b
  exact polar_read (shifted_read h a b) (shifted_read k a b)

theorem segre_get_read {r : Fin 3→Bi R[X]} {s : Fin 3→Bi R} {d : ℕ}
    (f : Bi R[X]→R[X]) (g : Bi R→R)
    (h : ∀ i,AtCap (f (r i)) d (g (s i))) :
    ColAtCap (Segre.get f (r 0) (r 1) (r 2)) d (Segre.get g (s 0) (s 1) (s 2)) :=
  ⟨h 0,h 1,h 2⟩

theorem segre_det_read {a b c : Segre.Col R[X]} {x y z : Segre.Col R} {d : ℕ}
    (ha : ColAtCap a d x) (hb : ColAtCap b d y) (hc : ColAtCap c d z) :
    AtCap (Segre.det a b c) (d+(d+d)) (Segre.det x y z) :=
  add
    (sub
      (mul ha.1 (sub (mul hb.2.1 hc.2.2) (mul hb.2.2 hc.2.1)))
      (mul hb.1 (sub (mul ha.2.1 hc.2.2) (mul ha.2.2 hc.2.1))))
    (mul hc.1 (sub (mul ha.2.1 hb.2.2) (mul ha.2.2 hb.2.1)))

end RKResearch.Certified.PolynomialCapRead
