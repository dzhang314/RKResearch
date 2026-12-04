module

public import RKCert.ReviewedNative.SmallIntegerRootResidue
public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.BivariateResidue
open _root_.RKResearch.Certified.IntegerPolyRootReplay.Kronecker

abbrev Tensor := List ZP
local notation "val" => IntegerPolyRootReplay.eval

variable {R : Type*} [CommRing R]

/-- Coefficients are ascending powers in the outer variable. -/
def evaluate (x y : R) : Tensor→R
  | []=>0
  | c::t=>val c x+y*evaluate x y t

def plus : Tensor→Tensor→Tensor
  | [],q=>q
  | p,[]=>p
  | a::p,b::q=>IntegerPolyRootReplay.add a b::plus p q

def scale (a : ZP) (p : Tensor) := p.map (IntegerPolyRootReplay.mul a)
def minus (p q : Tensor) := plus p (scale [-1] q)

def times : Tensor→Tensor→Tensor
  | [],_=>[]
  | a::p,q=>plus (scale a q) ([]::times p q)

def shift (p : Tensor) : ℕ→Tensor
  | 0=>p
  | n+1=>[]::shift p n

theorem evaluate_plus (x y : R) (p q : Tensor) :
    evaluate x y (plus p q)=evaluate x y p+evaluate x y q := by
  induction p generalizing q with
  | nil => simp only [plus,evaluate,zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [plus,evaluate,add_zero]
    | cons b q => simp only [plus,evaluate,IntegerPolyRootReplay.eval_add,ih]; ring

theorem evaluate_scale (x y : R) (a : ZP) (p : Tensor) :
    evaluate x y (scale a p)=val a x*evaluate x y p := by
  induction p with
  | nil => simp only [scale,List.map_nil,evaluate,mul_zero]
  | cons b p ih =>
    simp only [scale,List.map_cons,evaluate,IntegerPolyRootReplay.eval_mul,show
      evaluate x y (List.map (IntegerPolyRootReplay.mul a) p)=val a x*evaluate x y p from ih]
    ring

theorem evaluate_minus (x y : R) (p q : Tensor) :
    evaluate x y (minus p q)=evaluate x y p-evaluate x y q := by
  rw [minus,evaluate_plus,evaluate_scale]
  simp only [IntegerPolyRootReplay.eval,Int.cast_neg,Int.cast_one,mul_zero,add_zero,neg_one_mul,sub_eq_add_neg]

theorem evaluate_times (x y : R) (p q : Tensor) :
    evaluate x y (times p q)=evaluate x y p*evaluate x y q := by
  induction p with
  | nil => simp only [times,evaluate,zero_mul]
  | cons a p ih =>
    simp only [times,evaluate_plus,evaluate_scale,evaluate,IntegerPolyRootReplay.eval,
      zero_add,ih]
    ring

theorem evaluate_shift (x y : R) (p : Tensor) (n : ℕ) :
    evaluate x y (shift p n)=y^n*evaluate x y p := by
  induction n with
  | zero => simp only [shift,pow_zero,one_mul]
  | succ n ih =>
    simp only [shift,evaluate,IntegerPolyRootReplay.eval,zero_add,ih,pow_succ]
    ring

/-- Reduce each coefficient at the inner root after every outer step.
The length of the outer representation is unaffected. -/
def clean (p : ℤ) (H : ZP) (deg : ℕ) (f : Tensor) : Tensor :=
  f.map (SmallResidue.normalize p H deg)

theorem evaluate_clean (p : ℤ) (char : (p:R)=0) {H : ZP} {x : R}
    (root : val H x=0) (y : R) (d : ℕ) (f : Tensor) :
    evaluate x y (clean p H d f)=evaluate x y f := by
  induction f with
  | nil => rfl
  | cons c q ih =>
    change val (SmallResidue.normalize p H d c) x+y*evaluate x y (clean p H d q)=
      val c x+y*evaluate x y q
    rw [SmallResidue.eval_normalize p char root,ih]

/-- A descending pass removes outer coefficients using a supplied monic
relation. Soundness does not rely on the degree or monicity; those
properties are needed only to make the computed residue short. -/
def sweep (p : ℤ) (H : ZP) (d : ℕ) (M : Tensor) (e : ℕ) : ℕ→Tensor→Tensor
  | 0,f=>f
  | n+1,f=>sweep p H d M e n
      (clean p H d (minus f (shift (scale (f.getD (e+n) []) M) n)))

theorem evaluate_sweep (p : ℤ) (char : (p:R)=0) {H : ZP} {x : R}
    (root : val H x=0) {M : Tensor} {y : R} (outer : evaluate x y M=0)
    (d e n : ℕ) (f : Tensor) : evaluate x y (sweep p H d M e n f)=evaluate x y f := by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih =>
    rw [sweep,ih,evaluate_clean p char root,evaluate_minus,evaluate_shift,evaluate_scale,outer,
      mul_zero,mul_zero,sub_zero]

def trim : Tensor→Tensor
  | []=>[]
  | c::q=>match trim q with
    | []=>if c=[] then [] else [c]
    | d::r=>c::d::r

theorem evaluate_trim (x y : R) (f : Tensor) : evaluate x y (trim f)=evaluate x y f := by
  induction f with
  | nil=>rfl
  | cons c f ih =>
    cases h : trim f with
    | nil=>
      have z : evaluate x y f=0 := by simpa only [h,evaluate] using ih.symm
      by_cases h₀ : c=[]
      · simp only [trim,h,h₀,ite_true,evaluate,IntegerPolyRootReplay.eval,z,mul_zero,add_zero]
      · simp only [trim,h,h₀,ite_false,evaluate,z,mul_zero,add_zero]
    | cons d q =>
      have z : evaluate x y (d::q)=evaluate x y f := by simpa only [h] using ih
      have eq : trim (c::f)=c::d::q := by rw [trim,h]
      rw [eq]
      change val c x+y*evaluate x y (d::q)=val c x+y*evaluate x y f
      rw [z]

def normalized (p : ℤ) (H : ZP) (d : ℕ) (M : Tensor) (e : ℕ) (f : Tensor) : Tensor :=
  trim (sweep p H d M e (f.length-e) (clean p H d f))

theorem evaluate_normalized (p : ℤ) (char : (p:R)=0) {H : ZP} {x : R}
    (root : val H x=0) {M : Tensor} {y : R} (outer : evaluate x y M=0)
    (d e : ℕ) (f : Tensor) : evaluate x y (normalized p H d M e f)=evaluate x y f := by
  rw [normalized,evaluate_trim,evaluate_sweep p char root outer,evaluate_clean p char root]

/-- Integer bivariate circuits can be checked in the two simultaneous
residue relations; no lean compiler axiom is used. -/
def compute (p : ℤ) (H : ZP) (d : ℕ) (M : Tensor) (e : ℕ) : Circuit→Tensor
  | .atom f=>normalized p H d M e [f]
  | .y=>normalized p H d M e [[],[1]]
  | .add a b=>normalized p H d M e (plus (compute p H d M e a) (compute p H d M e b))
  | .sub a b=>normalized p H d M e (minus (compute p H d M e a) (compute p H d M e b))
  | .mul a b=>normalized p H d M e (times (compute p H d M e a) (compute p H d M e b))

theorem correct (p : ℤ) (char : (p:R)=0) {H : ZP} {x : R}
    (root : val H x=0) {M : Tensor} {y : R} (outer : evaluate x y M=0)
    (d e : ℕ) (f : Circuit) : evaluate x y (compute p H d M e f)=Kronecker.value x y f := by
  induction f <;>
    simp_all only [compute,evaluate_normalized p char root outer,evaluate_plus,evaluate_minus,
      evaluate_times,Kronecker.value,evaluate,IntegerPolyRootReplay.eval,Int.cast_one,
      mul_zero,add_zero,mul_one,zero_add]

end RKResearch.Certified.IntegerPolyRootReplay.BivariateResidue
