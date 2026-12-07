module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact principal-power congruences for a small element of an
arbitrary commutative ring. No discreteness or completeness of a
valuation is used, and the quadratic Newton step is internal. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.PrincipalPower

variable {R : Type*} [CommRing R]

def Near (x : R) (n : ℕ) (a b : R) : Prop := x^n∣a-b

theorem near_refl (x : R) (n : ℕ) (a : R) : Near x n a a := by
  exact ⟨0,by ring⟩

theorem near_symm {x a b : R} {n : ℕ} (h : Near x n a b) :
    Near x n b a := by
  obtain ⟨q,hq⟩:=h
  exact ⟨-q,by linear_combination -hq⟩

theorem near_trans {x a b c : R} {n : ℕ}
    (h : Near x n a b) (h' : Near x n b c) : Near x n a c := by
  obtain ⟨q,hq⟩:=h
  obtain ⟨q',hq'⟩:=h'
  exact ⟨q+q',by linear_combination hq+hq'⟩

theorem near_add {x a b c d : R} {n : ℕ}
    (h : Near x n a b) (h' : Near x n c d) :
    Near x n (a+c) (b+d) := by
  obtain ⟨q,hq⟩:=h
  obtain ⟨q',hq'⟩:=h'
  exact ⟨q+q',by linear_combination hq+hq'⟩

theorem near_mul {x a b c d : R} {n : ℕ}
    (h : Near x n a b) (h' : Near x n c d) :
    Near x n (a*c) (b*d) := by
  obtain ⟨q,hq⟩:=h
  obtain ⟨q',hq'⟩:=h'
  exact ⟨q*c+b*q',by linear_combination c*hq+b*hq'⟩

theorem near_shrink {x a b : R} {m n : ℕ} (mn : m≤n)
    (h : Near x n a b) : Near x m a b := by
  obtain ⟨q,hq⟩:=h
  refine ⟨x^(n-m)*q,?_⟩
  calc
    _=x^n*q:=hq
    _=x^m*(x^(n-m)*q):=by
      have e : x^n=x^m*x^(n-m):=by
        rw [←pow_add,show m+(n-m)=n by omega]
      rw [e]
      ring

theorem dvd_mul_unit_cancel {d u a : R} (unit : IsUnit u) (h : d∣u*a) :
    d∣a := by
  obtain ⟨v,hv⟩:=unit
  obtain ⟨q,hq⟩:=h
  refine ⟨(↑v⁻¹:R)*q,?_⟩
  calc
    a=((↑v⁻¹:R)*(↑v:R))*a:=by simp
    _=(↑v⁻¹:R)*(u*a):=by rw [hv];ring
    _=d*((↑v⁻¹:R)*q):=by rw [hq];ring

/-- Divide an already established power, rather than infer the same
divisibility by reducing in a residue field. -/
theorem dvd_power_cancel [IsDomain R] {x a : R} (nx : x≠0) (m n : ℕ)
    (h : x^(m+n)∣x^m*a) : x^n∣a := by
  obtain ⟨q,hq⟩:=h
  refine ⟨q,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero _ nx)
  calc
    _=x^(m+n)*q:=hq
    _=x^m*(x^n*q):=by rw [pow_add];ring

/-- Coefficients are in ascending order, so the two Horner
recurrences are exact over every commutative ring. -/
def horner : List R→R→R
  | [],_=>0
  | c::cs,z=>c+z*horner cs z

def difference : List R→R→R→R
  | [],_,_=>0
  | _::cs,a,b=>horner cs b+a*difference cs a b

theorem horner_difference (cs : List R) (a b : R) :
    horner cs a-horner cs b=(a-b)*difference cs a b := by
  induction cs with
  | nil=>simp [horner,difference]
  | cons c cs ih=>
    simp only [horner,difference]
    linear_combination a*ih

variable {S : Type*} [CommRing S]

theorem horner_map (f : R→+*S) (cs : List R) (z : R) :
    f (horner cs z)=horner (cs.map f) (f z) := by
  induction cs with
  | nil=>simp [horner]
  | cons c cs ih=>simp only [horner,List.map_cons,map_add,map_mul,ih]

theorem difference_map (f : R→+*S) (cs : List R) (a b : R) :
    f (difference cs a b)=difference (cs.map f) (f a) (f b) := by
  induction cs with
  | nil=>simp [difference]
  | cons c cs ih=>
    simp only [difference,List.map_cons,map_add,map_mul,horner_map,ih]

theorem difference_diagonal_read (f : R→+*S) (cs : List R) (a b : R)
    (same : f a=f b) :
    f (difference cs a b)=difference (cs.map f) (f b) (f b) := by
  rw [difference_map,same]

/-- A unit divided difference upgrades approximate root equality to
the required principal-power congruence. -/
theorem near_of_unit_difference (cs : List R) (a b x : R) (n : ℕ)
    (root : horner cs a=0) (approx : x^n∣horner cs b)
    (unit : IsUnit (difference cs a b)) : Near x n a b := by
  obtain ⟨q,hq⟩:=approx
  have e:=horner_difference cs a b
  rw [root,hq] at e
  apply dvd_mul_unit_cancel unit
  refine ⟨-q,?_⟩
  linear_combination -e

def quad (a b c w : R) := a*w^2+b*w+c

/-- One exact Newton correction modulo x². The approximating w0
need not be an exact root of the quadratic in the ambient field. -/
theorem quadratic_newton (a b c w x : R)
    (unit : IsUnit (2*a*w+b)) (approx : x∣quad a b c w) :
    ∃ w0 d : R,w=w0+x*d ∧ x^2∣quad a b c w0 := by
  obtain ⟨u,hu⟩:=unit
  obtain ⟨k,hk⟩:=approx
  let d : R:=(↑u⁻¹:R)*k
  have step : (x*d)*(2*a*w+b)=quad a b c w := calc
    _=((↑u⁻¹:R)*(↑u:R))*(x*k):=by rw [←hu];unfold d;ring
    _=x*k:=by simp
    _=_:=hk.symm
  refine ⟨w-x*d,d,by ring,?_⟩
  refine ⟨a*d^2,?_⟩
  unfold quad at step ⊢
  linear_combination -step

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.PrincipalPower
