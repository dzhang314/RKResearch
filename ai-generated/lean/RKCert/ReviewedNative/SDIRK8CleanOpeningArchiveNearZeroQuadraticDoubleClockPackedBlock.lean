module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedTrace
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! Check small integer summaries before casting. The row
append equation retains the original countdown and introduces
no additional expression or tape evaluator. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

section Ring
variable {R : Type*} [CommRing R]

/-- Split only at an actual list boundary. Re-starting with n
instead of n-p.length would change the inner powers of two. -/
theorem quadratic_double_scaled_row_append (g x : R) (n : ℕ) (p q : List ZP) :
    quadraticDoubleScaledRow g x n (p++q)=quadraticDoubleScaledRow g x n p+
      x^p.length*quadraticDoubleScaledRow g x (n-p.length) q := by
  induction p generalizing n with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.sub_zero,quadraticDoubleScaledRow,
      pow_zero,one_mul,zero_add]
  | cons a p ih =>
    have h : n-1-p.length=n-(a::p).length := by simp only [List.length_cons]; omega
    simp only [List.cons_append,quadraticDoubleScaledRow,ih,h,List.length_cons,pow_succ]
    ring

end Ring

theorem quadratic_double_zmod_of_exact_difference (n : ℕ) (x r q : ℤ)
    (h : x-r=(n:ℤ)*q) : (x:ZMod n)=(r:ZMod n) := by
  apply sub_eq_zero.mp
  rw [←Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x-r) n).mpr ⟨q,h⟩

theorem quadratic_double_zmod_of_remainder (n : ℕ) (x r : ℤ) (h : x%(n:ℤ)=r) :
    (x:ZMod n)=(r:ZMod n) :=
  (ZMod.intCast_mod x n).symm.trans (congrArg (fun a : ℤ => (a:ZMod n)) h)

/-- A square is paid by one exact integer multiply witness,
not by reduction of the lifted element in the finite ring. -/
theorem quadratic_double_packed_square (r d q : ℤ)
    (h : r^2-d=(quadraticDoublePackedModulus:ℤ)*q) :
    (r:QuadraticDoublePackedRing)^2=(d:QuadraticDoublePackedRing) := by
  have e := quadratic_double_zmod_of_exact_difference quadraticDoublePackedModulus (r^2) d q h
  simpa only [Int.cast_pow] using e

theorem quadratic_double_packed_atom_of_carry (p : ZP) (r q : ℤ)
    (h : IntegerPolyRootReplay.eval (p.take 6) (quadraticDoublePackedRadix:ℤ)-r=
      (quadraticDoublePackedRadix:ℤ)^6*q) :
    IntegerPolyRootReplay.eval (p.take 6) quadraticDoublePackedTime=(r:QuadraticDoublePackedRing) :=
  quadratic_double_packed_atom_of_emod quadraticDoublePackedRadix p r
    (Int.dvd_iff_emod_eq_zero.mp ⟨q,h⟩)

theorem quadratic_double_zmod_inner_step (n k : ℕ) (a x h r : ℤ)
    (e : ((2:ℤ)^k*a+x*h)%(n:ℤ)=r) :
    (2:ZMod n)^k*(a:ZMod n)+(x:ZMod n)*(h:ZMod n)=(r:ZMod n) := by
  have w := quadratic_double_zmod_of_remainder n ((2:ℤ)^k*a+x*h) r e
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using w

/-- A checked canonical carry never needs more than twice the
squared modulus for its unreduced inner affine expression. -/
theorem quadratic_double_inner_carry_bound (n k a x h : ℕ) (pos : 0<n)
    (hk : (2:ℕ)^k≤n) (ha : a<n) (hx : x<n) (hh : h<n) :
    (2:ℕ)^k*a+x*h<2*n^2 := by
  have p : (2:ℕ)^k*a<n*n :=
    (Nat.mul_le_mul_right a hk).trans_lt (Nat.mul_lt_mul_of_pos_left ha pos)
  have q : x*h<n*n :=
    (Nat.mul_le_mul_right h (Nat.le_of_lt hx)).trans_lt (Nat.mul_lt_mul_of_pos_left hh pos)
  calc
    _<n*n+n*n := Nat.add_lt_add p q
    _=_ := by ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
