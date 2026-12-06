module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.NearOrder
section ExactScalar
variable {R : Type*} [CommRing R]

/-- Both scalar factors are unconditional identities. -/
theorem rawTarget2 (p i a d : R) :
    (i-p*a)*((i+1)-p*d) -
      (i*(i+1)-p*i*(a+d)+p*(p-1)*a*d) =
      p*a*(d-1) := by ring

theorem rawTarget3 (p i a b d : R) :
    (i*(i+1)-p*i*(a+b)+p*(p-1)*a*b)*((i+2)-p*d) -
      (i*(i+1)*(i+2)-p*i*(i+1)*(a+b+d)+
       p*(p-1)*i*(a*b+a*d+b*d)-p*(p-1)*(p-2)*a*b*d) =
      -p*(d-1)*(2*(p-1)*a*b-i*(a+b)) := by ring

theorem unit_cancel_zero {x y : R} (hx : IsUnit x) (h : x*y=0) : y=0 :=
  hx.mul_left_cancel (by simpa only [mul_zero] using h)

theorem rawClock2 {p i a d : R} (hp : IsUnit p)
    (h : (i-p*a)*((i+1)-p*d) =
      i*(i+1)-p*i*(a+d)+p*(p-1)*a*d) :
    a*(d-1)=0 := by
  have he := rawTarget2 p i a d
  rw [h, sub_self] at he
  exact unit_cancel_zero hp (by simpa only [mul_assoc] using he.symm)

theorem rawClock3 {p i a b d : R} (hp : IsUnit p) (hi : IsUnit i)
    (hmid : b*(d-1)=0)
    (h : (i*(i+1)-p*i*(a+b)+p*(p-1)*a*b)*((i+2)-p*d) =
      i*(i+1)*(i+2)-p*i*(i+1)*(a+b+d)+
      p*(p-1)*i*(a*b+a*d+b*d)-p*(p-1)*(p-2)*a*b*d) :
    a*(d-1)=0 := by
  have he := rawTarget3 p i a b d
  rw [h, sub_self] at he
  have hz : p * (i * (a*(d-1))) = 0 := by
    calc
      _ = -p*(d-1)*(2*(p-1)*a*b-i*(a+b)) +
          p*(2*(p-1)*a-i)*(b*(d-1)) := by ring
      _ = 0 := by rw [← he, hmid, mul_zero, add_zero]
  exact unit_cancel_zero hi (unit_cancel_zero hp hz)

/-- No characteristic-zero assumption: the factorial being a unit is enough. -/
theorem natUnitOfFactorial {p n : ℕ} (hf : IsUnit (p.factorial : R))
    (hn : 0 < n) (hnp : n ≤ p) : IsUnit (n : R) :=
  isUnit_iff_dvd_one.mpr ((Nat.cast_dvd_cast (Nat.dvd_factorial hn hnp)).trans
    (isUnit_iff_dvd_one.mp hf))

/-- Zero-based indices. Only the gap-three identity starting at stage 2
is needed; all later clocks follow by repeatedly using gap two. -/
theorem terminalClocks (p : ℕ) (hp : 5 ≤ p) (c : ℕ → R)
    (hc : IsUnit (c 1))
    (h2 : ∀ i, i+2 < p → c i*(c (i+2)-1)=0)
    (h3 : c 1*(c 4-1)=0) :
    ∀ i, 3 ≤ i → i < p → c i=1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hip
    by_cases h : i=3
    · subst i
      exact sub_eq_zero.mp (unit_cancel_zero hc (h2 1 (by omega)))
    by_cases h' : i=4
    · subst i
      exact sub_eq_zero.mp (unit_cancel_zero hc h3)
    have hprev : c (i-2)=1 := ih (i-2) (by omega) (by omega) (by omega)
    have hz := h2 (i-2) (by omega)
    rw [show i-2+2=i by omega, hprev, one_mul] at hz
    exact sub_eq_zero.mp hz
end ExactScalar
end RKCert.NearOrder
