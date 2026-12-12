module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01SixModel
public import RKCert.ReviewedNative.IntegerKroneckerCircuit
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact graded integer numerators for a two-input scalar circuit.
The interpretation never divides: a stored exponent records the
literal power of 1470 on the actual value. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open IntegerPolyRootReplay
open VerticalCenter1Model (centerOneCubic)
open RKResearch.Certified.CubicCubicQuadraticReplay (a2 a3 v2 v3)

structure A01Scaled where
  numerator : A01Six
  exponent : ℕ

def a01ScaleUp (n : ℕ) (p : A01Scaled) : A01Six :=
  a01SixMul (a01SixCast ((1470:ℤ)^(n-p.exponent))) p.numerator

def a01ScaledCast (k : ℤ) : A01Scaled := ⟨a01SixCast k,0⟩

def a01ScaledDiagonal : A01Scaled :=
  ⟨((0,0),(1,0),(0,0)),1⟩

def a01ScaledOpening : A01Scaled :=
  ⟨((0,1),(0,0),(0,0)),0⟩

def a01SixSub : A01Six→A01Six→A01Six := a3 (a2 (· - ·))

def a01ScaledAdd (p q : A01Scaled) : A01Scaled :=
  let n:=max p.exponent q.exponent
  ⟨a01SixAdd (a01ScaleUp n p) (a01ScaleUp n q),n⟩

def a01ScaledSub (p q : A01Scaled) : A01Scaled :=
  let n:=max p.exponent q.exponent
  ⟨a01SixSub (a01ScaleUp n p) (a01ScaleUp n q),n⟩

def a01ScaledMul (p q : A01Scaled) : A01Scaled :=
  ⟨a01SixMul p.numerator q.numerator,p.exponent+q.exponent⟩

def a01ScaledAtom : ZP→A01Scaled
  | []=>a01ScaledCast 0
  | c::p=>match p with
    | []=>a01ScaledCast c
    | _::_=>a01ScaledAdd (a01ScaledCast c)
        (a01ScaledMul a01ScaledDiagonal (a01ScaledAtom p))

def a01ScaledEval : Kronecker.Circuit→A01Scaled
  | .atom f=>a01ScaledAtom f
  | .y=>a01ScaledOpening
  | .add p q=>a01ScaledAdd (a01ScaledEval p) (a01ScaledEval q)
  | .sub p q=>a01ScaledSub (a01ScaledEval p) (a01ScaledEval q)
  | .mul p q=>a01ScaledMul (a01ScaledEval p) (a01ScaledEval q)

variable {R : Type*} [CommRing R]

def A01Fits (a u : R) (p : A01Scaled) (y : R) : Prop :=
  a01SixRead ((1470:R)*a) u p.numerator=(1470:R)^p.exponent*y

theorem a01_six_read_sub (x u : R) (p q : A01Six) :
    a01SixRead x u (a01SixSub p q)=a01SixRead x u p-a01SixRead x u q := by
  simp only [a01SixSub,a01SixRead,a01OpeningRead,a2,a3,v2,v3,Int.cast_sub]
  ring

theorem a01_scale_up_read (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    {p : A01Scaled} {y : R} {n : ℕ} (h : A01Fits a u p y) (hn : p.exponent≤n) :
    a01SixRead ((1470:R)*a) u (a01ScaleUp n p)=(1470:R)^n*y := by
  change a01SixRead ((1470:R)*a) u p.numerator=(1470:R)^p.exponent*y at h
  rw [a01ScaleUp,a01_six_read_mul a u clean cubic,a01_six_read_cast,h,Int.cast_pow,
    Int.cast_ofNat,←mul_assoc,←pow_add,Nat.sub_add_cancel hn]

theorem a01_scaled_cast_fits (a u : R) (k : ℤ) : A01Fits a u (a01ScaledCast k) (k:R) := by
  simp only [A01Fits,a01ScaledCast,a01_six_read_cast,pow_zero,one_mul]

theorem a01_scaled_diagonal_fits (a u : R) : A01Fits a u a01ScaledDiagonal a := by
  simp [A01Fits,a01ScaledDiagonal,a01SixRead,a01OpeningRead,v2,v3]

theorem a01_scaled_opening_fits (a u : R) : A01Fits a u a01ScaledOpening u := by
  simp [A01Fits,a01ScaledOpening,a01SixRead,a01OpeningRead,v2,v3]

theorem a01_scaled_add_fits (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    {p q : A01Scaled} {s t : R} (hp : A01Fits a u p s) (hq : A01Fits a u q t) :
    A01Fits a u (a01ScaledAdd p q) (s+t) := by
  simp only [A01Fits,a01ScaledAdd,a01_six_read_add,
    a01_scale_up_read a u clean cubic hp (le_max_left _ _),
    a01_scale_up_read a u clean cubic hq (le_max_right _ _),mul_add]

theorem a01_scaled_sub_fits (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    {p q : A01Scaled} {s t : R} (hp : A01Fits a u p s) (hq : A01Fits a u q t) :
    A01Fits a u (a01ScaledSub p q) (s-t) := by
  simp only [A01Fits,a01ScaledSub,a01_six_read_sub,
    a01_scale_up_read a u clean cubic hp (le_max_left _ _),
    a01_scale_up_read a u clean cubic hq (le_max_right _ _),mul_sub]

theorem a01_scaled_mul_fits (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    {p q : A01Scaled} {s t : R} (hp : A01Fits a u p s) (hq : A01Fits a u q t) :
    A01Fits a u (a01ScaledMul p q) (s*t) := by
  change a01SixRead ((1470:R)*a) u p.numerator=(1470:R)^p.exponent*s at hp
  change a01SixRead ((1470:R)*a) u q.numerator=(1470:R)^q.exponent*t at hq
  simp only [A01Fits,a01ScaledMul,a01_six_read_mul a u clean cubic,hp,hq,pow_add]
  ring

theorem a01_scaled_atom_fits (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (f : ZP) : A01Fits a u (a01ScaledAtom f) (IntegerPolyRootReplay.eval f a) := by
  induction f with
  | nil=>
    simpa only [IntegerPolyRootReplay.eval,Int.cast_zero,a01ScaledAtom] using
      a01_scaled_cast_fits a u 0
  | cons c f ih=>
    cases f with
    | nil=>
      simpa only [IntegerPolyRootReplay.eval,mul_zero,add_zero,a01ScaledAtom] using
        a01_scaled_cast_fits a u c
    | cons e p =>
      change A01Fits a u (a01ScaledAdd (a01ScaledCast c)
        (a01ScaledMul a01ScaledDiagonal (a01ScaledAtom (e::p))))
        ((c:R)+a*IntegerPolyRootReplay.eval (e::p) a)
      exact a01_scaled_add_fits a u clean cubic (a01_scaled_cast_fits a u c)
        (a01_scaled_mul_fits a u clean cubic (a01_scaled_diagonal_fits a u) ih)

theorem a01_scaled_eval_fits (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (c : Kronecker.Circuit) :
    A01Fits a u (a01ScaledEval c) (Kronecker.value a u c) := by
  induction c with
  | atom f=>exact a01_scaled_atom_fits a u clean cubic f
  | y=>exact a01_scaled_opening_fits a u
  | add _ _ hp hq=>exact a01_scaled_add_fits a u clean cubic hp hq
  | sub _ _ hp hq=>exact a01_scaled_sub_fits a u clean cubic hp hq
  | mul _ _ hp hq=>exact a01_scaled_mul_fits a u clean cubic hp hq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
