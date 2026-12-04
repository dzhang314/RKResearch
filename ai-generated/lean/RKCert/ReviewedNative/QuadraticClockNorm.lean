module

public import RKCert.ReviewedNative.GradedSylvesterEvaluationRows
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.QuadraticClockNorm
open Polynomial
variable {R : Type*} [CommRing R]

/-- Coordinates of Yⁿ modulo Y²+bY+ac. The scaled variable Y=cX
avoids inverting the leading coefficient c even at an original point. -/
def pair (a b c : R) : ℕ→R×R
  | 0=>(1,0)
  | n+1=>let t:=pair a b c n;(-a*c*t.2,t.1-b*t.2)

theorem pair_value {a b c x : R} (h : a+b*x+c*x^2=0) (n : ℕ) :
    (pair a b c n).1+(c*x)*(pair a b c n).2=(c*x)^n := by
  induction n with
  | zero=>simp [pair]
  | succ n ih=>
    rw [pair,pow_succ,←ih]
    linear_combination -c*(pair a b c n).2*h

noncomputable def coord (second : Bool) (a b c : R) (p : R[X]) : R :=
  ∑i:Fin 7,p.coeff i*c^(6-(i:ℕ))*(if second then (pair a b c i).2 else (pair a b c i).1)

noncomputable def norm (a b c : R) (p : R[X]) : R :=
  let r:=coord false a b c p;let s:=coord true a b c p
  r^2-b*r*s+a*c*s^2

theorem power_parts (c x : R) (i : Fin 7) :
    c^(6-(i:ℕ))*(c*x)^(i:ℕ)=c^6*x^(i:ℕ) := by
  fin_cases i <;>norm_num <;>ring

variable {K : Type*} [Field K]

theorem coordinate_read {a b c x : K} (h : a+b*x+c*x^2=0) (p : K[X]) (fit : p.natDegree≤6) :
    coord false a b c p+(c*x)*coord true a b c p=c^6*p.eval x := by
  rw [coord,coord,Finset.mul_sum,←Finset.sum_add_distrib,
    ←PaddedProjection.read_coefficients p 7 x (by omega),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_true,Bool.false_eq_true,ite_false]
  calc
    _=p.coeff i*c^(6-(i:ℕ))*((pair a b c i).1+(c*x)*(pair a b c i).2):=by ring
    _=p.coeff i*(c^(6-(i:ℕ))*(c*x)^(i:ℕ)):=by rw [pair_value h];ring
    _=_:=by rw [power_parts];ring

/-- A genuine common root kills the original integral norm even if the
leading quadratic coefficient vanishes at this root. -/
theorem norm_zero {a b c x : K} (h : a+b*x+c*x^2=0) (p : K[X])
    (fit : p.natDegree≤6) (root : p.eval x=0) : norm a b c p=0 := by
  let r:=coord false a b c p
  let s:=coord true a b c p
  have z : r+c*x*s=0:=by simpa only [root,mul_zero] using coordinate_read h p fit
  change r^2-b*r*s+a*c*s^2=0
  linear_combination (r-b*s-c*x*s)*z+c*s^2*h

theorem map_pair {S : Type*} [CommRing S] (φ : R→+*S) (a b c : R) (n : ℕ) :
    (φ (pair a b c n).1,φ (pair a b c n).2)=pair (φ a) (φ b) (φ c) n := by
  induction n with
  | zero=>simp [pair]
  | succ n ih=>
    have f : φ (pair a b c n).1=(pair (φ a) (φ b) (φ c) n).1:=congrArg Prod.fst ih
    have s : φ (pair a b c n).2=(pair (φ a) (φ b) (φ c) n).2:=congrArg Prod.snd ih
    simp only [pair,map_mul,map_neg,map_sub,f,s]

theorem map_coord {S : Type*} [CommRing S] (φ : R→+*S) (key : Bool) (a b c : R) (p : R[X]) :
    φ (coord key a b c p)=coord key (φ a) (φ b) (φ c) (p.map φ):=by
  unfold coord
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have f:=congrArg Prod.fst (map_pair φ a b c i)
  have s:=congrArg Prod.snd (map_pair φ a b c i)
  cases key <;>simp only [map_mul,map_pow,coeff_map,Bool.false_eq_true,ite_false,ite_true] <;>
    first | rw [show φ (pair a b c i).1=_ from f] | rw [show φ (pair a b c i).2=_ from s]

theorem map_norm {S : Type*} [CommRing S] (φ : R→+*S) (a b c : R) (p : R[X]) :
    φ (norm a b c p)=norm (φ a) (φ b) (φ c) (p.map φ):=by
  simp only [norm,map_pow,map_sub,map_add,map_mul,map_coord]

end RKResearch.Certified.QuadraticClockNorm
