module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSlotFour
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticFaceUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A pair of exact time-five reads suffices for the original
discriminant. The two cleared sample fits are explicit. The
only nonvanishing test is a named characteristic-zero norm. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

structure QuadraticDoubleZ4 where
  r : ℤ
  s : ℤ
  t : ℤ
  v : ℤ
  deriving DecidableEq

namespace QuadraticDoubleZ4

def scale (n : ℤ) (x : QuadraticDoubleZ4) : QuadraticDoubleZ4 :=
  ⟨n*x.r,n*x.s,n*x.t,n*x.v⟩

def sub (x y : QuadraticDoubleZ4) : QuadraticDoubleZ4 :=
  ⟨x.r-y.r,x.s-y.s,x.t-y.t,x.v-y.v⟩

def mul (x y : QuadraticDoubleZ4) : QuadraticDoubleZ4 :=
  ⟨x.r*y.r+2*x.s*y.s+3*x.t*y.t+6*x.v*y.v,
    x.r*y.s+x.s*y.r+3*(x.t*y.v+x.v*y.t),
    x.r*y.t+x.t*y.r+2*(x.s*y.v+x.v*y.s),
    x.r*y.v+x.v*y.r+x.s*y.t+x.t*y.s⟩

def norm (x : QuadraticDoubleZ4) : ℤ :=
  (x.r^2+3*x.t^2-2*(x.s^2+3*x.v^2))^2-3*(2*x.r*x.t-4*x.s*x.v)^2

variable {K : Type*} [CommRing K]

def read (a b : K) (x : QuadraticDoubleZ4) : K :=
  ((x.r:K)+a*(x.s:K))+b*((x.t:K)+a*(x.v:K))

theorem read_scale (a b : K) (n : ℤ) (x : QuadraticDoubleZ4) :
    read a b (scale n x)=(n:K)*read a b x := by
  simp only [read,scale,Int.cast_mul]
  ring

theorem read_sub (a b : K) (x y : QuadraticDoubleZ4) :
    read a b (sub x y)=read a b x-read a b y := by
  simp only [read,sub,Int.cast_sub]
  ring

private theorem pair_mul (z n : K) (h : z^2=n) (r s t v : K) :
    (r+z*s)*(t+z*v)=r*t+n*s*v+z*(r*v+s*t) := by
  linear_combination (s*v)*h

theorem read_mul (a b : K) (ha : a^2=2) (hb : b^2=3) (x y : QuadraticDoubleZ4) :
    read a b (mul x y)=read a b x*read a b y := by
  simp only [read,mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rw [pair_mul b 3 hb,
    mul_assoc (3:K) ((x.t:K)+a*(x.v:K)) ((y.t:K)+a*(y.v:K))]
  simp only [pair_mul a 2 ha]
  ring

theorem read_ne_zero_of_norm {L : Type*} [Field L] [CharZero L] (a b : L) (ha : a^2=2) (hb : b^2=3)
    (x : QuadraticDoubleZ4) (h : x.norm≠0) : read a b x≠0 := by
  have e : (x.norm:L)≠0 := Int.cast_ne_zero.mpr h
  have hn : ((x.r:L)^2+3*(x.t:L)^2-2*((x.s:L)^2+3*(x.v:L)^2))^2-
      3*(2*(x.r:L)*(x.t:L)-4*(x.s:L)*(x.v:L))^2≠0 := by
    simpa only [norm,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using e
  have ne := biquad_ne_zero_of_norm a b (x.r:L) (x.s:L) (x.t:L) (x.v:L) ha hb hn
  intro bad
  apply ne
  unfold read at bad
  linear_combination bad

end QuadraticDoubleZ4

def quadraticDoubleIntA : QuadraticDoubleZ4 :=
  let u : QuadraticDoubleZ4 := ⟨544,-384,0,0⟩
  (QuadraticDoubleZ4.mul (u.mul (u.mul u)) ⟨180,0,108,0⟩).scale ((2:ℤ)^18*192)

def quadraticDoubleIntC (h0 : QuadraticDoubleZ4) : QuadraticDoubleZ4 := h0.scale ((2:ℤ)^24)

def quadraticDoubleIntB (h0 h1 : QuadraticDoubleZ4) : QuadraticDoubleZ4 :=
  ((h1.sub h0).scale ((2:ℤ)^24)).sub quadraticDoubleIntA

def quadraticDoubleDiscNumerator (h0 h1 : QuadraticDoubleZ4) : QuadraticDoubleZ4 :=
  let b := quadraticDoubleIntB h0 h1
  (b.mul b).sub ((quadraticDoubleIntA.mul (quadraticDoubleIntC h0)).scale 4)

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticDoubleSample (b z : K) : K[X] :=
  quadraticDoubleSeed b+(X:K[X])^2*C z

noncomputable def quadraticDoubleHeadA (F : (K[X])[X]) (b : K) : K :=
  ((F.map (evalRingHom (0:K))).taylor (quadraticDoubleOrdinate b)).coeff 2

noncomputable def quadraticDoubleHeadB (F : (K[X])[X]) (b : K) : K :=
  (F.derivative.eval (C (quadraticDoubleOrdinate b))).coeff 1

noncomputable def quadraticDoubleHeadC (F : (K[X])[X]) (b : K) : K :=
  (F.eval (C (quadraticDoubleOrdinate b))).coeff 2

omit [CharZero K] in
theorem quadratic_double_sample_five_read (P G : (K[X])[X]) (seed : K[X]) (z A B D : K)
    (chart : P.comp (C seed+C ((X:K[X])^2)*X)=C ((X:K[X])^5)*G)
    (head : G.map (evalRingHom (0:K))=C D+C B*X+C A*X^2) :
    (P.eval (seed+(X:K[X])^2*C z)).coeff 5=D+B*z+A*z^2 := by
  have e := congrArg (fun Q : (K[X])[X] => Q.eval (C z)) chart
  have r : P.eval (seed+(X:K[X])^2*C z)=(X:K[X])^5*G.eval (C z) := by
    simpa only [eval_comp,eval_add,eval_C,eval_mul,eval_X] using e
  have h : (G.eval (C z)).coeff 0=(G.map (evalRingHom (0:K))).eval z := by
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom (0:K)) (G.eval (C z))=_
    rw [←eval_map_apply,coe_evalRingHom,eval_C]
  rw [r,show ((X:K[X])^5*G.eval (C z)).coeff 5=(G.eval (C z)).coeff 0
    from coeff_X_pow_mul _ 5 0,h,head]
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X]

private theorem double_int_a_read (a b A : K) (ha : a^2=2) (hb : b^2=3)
    (lead : (2:K)^24*A=(quadraticCrossFirst (1+a))^3*(-18*(-10-6*b))*(8*b)^2) :
    quadraticDoubleIntA.read a b=(2:K)^42*A := by
  have u₁ : ((1+a)-1)^2=2 := by linear_combination ha
  have u₂ : ((1+a)-2)^2=3-2*a := by linear_combination ha
  have D : quadraticCrossDiscriminant (1+a)=3-2*a := by
    unfold quadraticCrossDiscriminant
    linear_combination (2:K)*ha
  have u : quadraticCrossFirst (1+a)=544-384*a := by
    rw [quadraticCrossFirst,u₁,u₂,D]
    linear_combination (128:K)*ha
  have w : (8*b)^2=192 := by linear_combination (64:K)*hb
  rw [u,w] at lead
  calc
    _=(2:K)^18*((544-384*a)^3*(-18*(-10-6*b))*192) := by
      dsimp only [quadraticDoubleIntA]
      rw [QuadraticDoubleZ4.read_scale,QuadraticDoubleZ4.read_mul a b ha hb,
        QuadraticDoubleZ4.read_mul a b ha hb,QuadraticDoubleZ4.read_mul a b ha hb]
      simp only [QuadraticDoubleZ4.read,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_zero,
        Int.cast_ofNat]
      ring
    _=(2:K)^18*((2:K)^24*A) := by rw [lead]
    _=_ := by rw [←mul_assoc,←pow_add]

theorem actual_quadratic_double_discriminant_of_two_five_reads (a b : K)
    (ha : a^2=2) (hb : b^2=3) (F : (K[X])[X])
    (chart : quadraticClockChart a b=C ((X:K[X])^3)*F)
    (dbl : (X:K[X])^2∣(F.map (evalRingHom (0:K))).taylor (quadraticDoubleOrdinate b))
    (lead : (2:K)^24*quadraticDoubleHeadA F b=
      (quadraticCrossFirst (1+a))^3*(-18*(-10-6*b))*(8*b)^2)
    (h0 h1 : QuadraticDoubleZ4)
    (fit0 : (2:K)^18*((archiveOppositeS (X:K[X]) (C (1+a))).eval
      (quadraticDoubleSample b 0)).coeff 5=h0.read a b)
    (fit1 : (2:K)^18*((archiveOppositeS (X:K[X]) (C (1+a))).eval
      (quadraticDoubleSample b 1)).coeff 5=h1.read a b)
    (norm : (quadraticDoubleDiscNumerator h0 h1).norm≠0) :
    (quadraticDoubleHeadB F b)^2-
      4*quadraticDoubleHeadA F b*quadraticDoubleHeadC F b≠0 := by
  let P := archiveOppositeS (X:K[X]) (C (1+a))
  let A := quadraticDoubleHeadA F b
  let B := quadraticDoubleHeadB F b
  let D := quadraticDoubleHeadC F b
  obtain ⟨G,g,head₀⟩ := quadratic_double_original_next_face a b F chart dbl
    (actual_quadratic_double_slot_four_zero a b ha hb)
  have head : G.map (evalRingHom (0:K))=C D+C B*X+C A*X^2 := head₀
  have read (z : K) : (P.eval (quadraticDoubleSample b z)).coeff 5=D+B*z+A*z^2 :=
    quadratic_double_sample_five_read P G (quadraticDoubleSeed b) z A B D g head
  change (2:K)^18*(P.eval (quadraticDoubleSample b 0)).coeff 5=h0.read a b at fit0
  change (2:K)^18*(P.eval (quadraticDoubleSample b 1)).coeff 5=h1.read a b at fit1
  rw [read 0] at fit0
  rw [read 1] at fit1
  have ra : quadraticDoubleIntA.read a b=(2:K)^42*A := double_int_a_read a b A ha hb lead
  have rd : (quadraticDoubleIntC h0).read a b=(2:K)^42*D := by
    rw [quadraticDoubleIntC,QuadraticDoubleZ4.read_scale,←fit0,Int.cast_pow,Int.cast_ofNat]
    rw [←mul_assoc,←pow_add]
    ring
  have rb : (quadraticDoubleIntB h0 h1).read a b=(2:K)^42*B := by
    rw [quadraticDoubleIntB,QuadraticDoubleZ4.read_sub,QuadraticDoubleZ4.read_scale,
      QuadraticDoubleZ4.read_sub,←fit0,←fit1,ra,Int.cast_pow,Int.cast_ofNat]
    rw [←mul_sub,←mul_assoc,←pow_add]
    ring
  have e : (quadraticDoubleDiscNumerator h0 h1).read a b=
      ((2:K)^42)^2*(B^2-4*A*D) := by
    simp only [quadraticDoubleDiscNumerator,QuadraticDoubleZ4.read_sub,QuadraticDoubleZ4.read_scale,
      QuadraticDoubleZ4.read_mul a b ha hb,rb,ra,rd,Int.cast_ofNat]
    ring
  have n := QuadraticDoubleZ4.read_ne_zero_of_norm a b ha hb _ norm
  change B^2-4*A*D≠0
  intro h
  apply n
  rw [e,h,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
