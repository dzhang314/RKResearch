module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockDiscBridge
public import RKCert.ReviewedNative.SDIRK8ClockTensorNilpotentCut
public import RKCert.ReviewedNative.ValuationMonicTimeJetModel
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSlotFour
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact stock ingress for the integer width-six evaluator.
The inner countdown is the remaining total-degree allowance,
so no division or atom copy is needed to clear the halves. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial RegularClock RegularClock.KroneckerSource
open IntegerPolyRootReplay (ZP)
open VerticalHistorical
  (I38JetModel i38JetMap i38JetMk i38_jet_mk_nil i38_jet_map_coeff)

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

def quadraticDoubleScaledRow (g x : R) : ℕ → List ZP → R
  | _,[] => 0
  | n,p::ps => (2:R)^n*IntegerPolyRootReplay.eval (p.take 6) g+
      x*quadraticDoubleScaledRow g x (n-1) ps

def quadraticDoubleScaledTensor (g x y : R) : ℕ → List (List ZP) → R
  | _,[] => 0
  | n,p::ps => quadraticDoubleScaledRow g x n p+
      y*quadraticDoubleScaledTensor g x y (n-1) ps

private theorem double_scaled_row_exact (g a : R) (nil : g^6=0) (n : ℕ) (p : List ZP)
    (short : p.length≤n+1) :
    quadraticDoubleScaledRow g (2*a) n p=
      (2:R)^n*horner a (p.map (fun v=>IntegerPolyRootReplay.eval v g)) := by
  induction p generalizing n with
  | nil => simp only [quadraticDoubleScaledRow,List.map_nil,horner,mul_zero]
  | cons p ps ih =>
    cases n with
    | zero =>
      have h : ps.length=0 := by simp only [List.length_cons] at short; omega
      have e : ps=[] := List.length_eq_zero_iff.mp h
      subst ps
      simp only [quadraticDoubleScaledRow,List.map_cons,List.map_nil,horner,pow_zero,mul_zero,add_zero,
        one_mul,←eval_integer_take_of_power_zero g 6 nil p]
    | succ n =>
      have h : ps.length≤n+1 := by simp only [List.length_cons] at short; omega
      simp only [quadraticDoubleScaledRow,List.map_cons,horner,Nat.succ_sub_one,ih n h,
        ←eval_integer_take_of_power_zero g 6 nil p,pow_succ]
      ring

theorem quadratic_double_scaled_tensor_exact (g a b : R) (nil : g^6=0) (n : ℕ)
    (p : List (List ZP)) (bound : triangleDegree p≤n) :
    quadraticDoubleScaledTensor g (2*a) (2*b) n p=(2:R)^n*tensorValue g a b p := by
  induction p generalizing n with
  | nil => simp only [quadraticDoubleScaledTensor,tensorValue,List.map_nil,horner,mul_zero]
  | cons p ps ih =>
    cases ps with
    | nil =>
      have h : p.length≤n+1 := by change p.length-1≤n at bound; omega
      simp only [quadraticDoubleScaledTensor,mul_zero,add_zero,tensorValue,List.map_cons,List.map_nil,horner]
      exact double_scaled_row_exact g a nil n p h
    | cons q qs =>
      have h : max (p.length-1) (1+triangleDegree (q::qs))≤n := bound
      have hp : p.length≤n+1 := by
        have t := (le_max_left _ _).trans h
        omega
      have ht : 1+triangleDegree (q::qs)≤n := (le_max_right _ _).trans h
      cases n with
      | zero => omega
      | succ n =>
        have tail : triangleDegree (q::qs)≤n := by omega
        change quadraticDoubleScaledRow g (2*a) (n+1) p+
          (2*b)*quadraticDoubleScaledTensor g (2*a) (2*b) (n+1-1) (q::qs)=
            (2:R)^(n+1)*(horner a (p.map (fun v=>IntegerPolyRootReplay.eval v g))+
              b*tensorValue g a b (q::qs))
        rw [Nat.add_sub_cancel,double_scaled_row_exact g a nil (n+1) p hp,ih n tail,pow_succ]
        ring

private theorem double_scaled_row_map (f : R→+*S) (g x : R) (n : ℕ) (p : List ZP) :
    f (quadraticDoubleScaledRow g x n p)=quadraticDoubleScaledRow (f g) (f x) n p := by
  induction p generalizing n with
  | nil => exact map_zero f
  | cons p ps ih =>
    simp only [quadraticDoubleScaledRow,map_add,map_mul,map_pow,map_ofNat,
      IntegerPolyRootReplay.Kronecker.map_horner,ih]

theorem quadratic_double_scaled_tensor_map (f : R→+*S) (g x y : R) (n : ℕ) (p : List (List ZP)) :
    f (quadraticDoubleScaledTensor g x y n p)=quadraticDoubleScaledTensor (f g) (f x) (f y) n p := by
  induction p generalizing n with
  | nil => exact map_zero f
  | cons p ps ih =>
    simp only [quadraticDoubleScaledTensor,map_add,map_mul,double_scaled_row_map,ih]

end Ring

section Field
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Nontrivial A]

noncomputable def quadraticDoubleSampleTwo (b z : K) : K[X] :=
  C (3+b)+X*C (27+15*b)+X^2*C (2*z)

private theorem double_sample_twice (b z : K) :
    (2:K[X])*quadraticDoubleSample b z=quadraticDoubleSampleTwo b z := by
  have d (r : K) : (C (2:K):K[X])*C (r/2)=C r := by
    rw [←map_mul]
    congr 1
    ring
  change (2:K[X])*(C ((3+b)/2)+X*C ((27+15*b)/2)+X^2*C z)=
    C (3+b)+X*C (27+15*b)+X^2*C (2*z)
  rw [show (2:K[X])=C (2:K) from (map_ofNat (C:K→+*K[X]) 2).symm]
  calc
    _=C (2:K)*C ((3+b)/2)+X*(C (2:K)*C ((27+15*b)/2))+X^2*(C (2:K)*C z) := by ring
    _=_ := by rw [d,d,←map_mul]

/-- The exact regular tensor before extraction of the single
fifth coefficient. Concrete checks may use any short model. -/
theorem quadratic_double_width_six_scaled_read (a b z : K) :
    i38JetMk K 5 (C ((2:K)^18)*((archiveOppositeS (X:K[X]) (C (1+a))).eval
        (quadraticDoubleSample b z))) =
      quadraticDoubleScaledTensor (i38JetMk K 5 X)
        (i38JetMk K 5 (2*C (1+a)+quadraticDoubleSampleTwo b z))
        (i38JetMk K 5 (C (1+a)*quadraticDoubleSampleTwo b z)) 18 SymmetricSource.coefficients := by
  let f := i38JetMk K 5
  let U : K[X] := C (1+a)
  let V := quadraticDoubleSample b z
  have fa : f (2*U+quadraticDoubleSampleTwo b z)=2*f (U+V) := by
    rw [←double_sample_twice b z]
    change f (2*U+2*V)=2*f (U+V)
    rw [←mul_add,map_mul,map_ofNat]
  have fb : f (U*quadraticDoubleSampleTwo b z)=2*f (U*V) := by
    rw [←double_sample_twice b z]
    change f (U*(2*V))=2*f (U*V)
    rw [map_mul,map_mul,map_ofNat,map_mul]
    ring
  have cut := quadratic_double_scaled_tensor_exact (f (X:K[X])) (f (U+V)) (f (U*V))
    (i38_jet_mk_nil (K:=K) 5) 18 SymmetricSource.coefficients coefficients_triangle.le
  change f (C ((2:K)^18)*(archiveOppositeS (X:K[X]) U).eval V)=_
  rw [double_clock_tensor_eval, map_mul, FrontClock.map_tensor]
  rw [show C ((2:K)^18)=(2:K[X])^18 by simp only [map_pow,map_ofNat],map_pow,map_ofNat]
  change _=quadraticDoubleScaledTensor (f X) (f (2*U+quadraticDoubleSampleTwo b z))
    (f (U*quadraticDoubleSampleTwo b z)) 18 SymmetricSource.coefficients
  rw [fa,fb]
  exact cut.symm

theorem quadratic_double_five_read_of_model (f : A→+*K) (a b z : K)
    (t u v : I38JetModel A 5)
    (ht : i38JetMap f 5 t=i38JetMk K 5 X)
    (hu : i38JetMap f 5 u=i38JetMk K 5 (2*C (1+a)+quadraticDoubleSampleTwo b z))
    (hv : i38JetMap f 5 v=i38JetMk K 5 (C (1+a)*quadraticDoubleSampleTwo b z))
    (d : A)
    (fit : MonicCoefficientModel.coeff
      (quadraticDoubleScaledTensor t u v 18 SymmetricSource.coefficients) (5:Fin 6)=d) :
    (2:K)^18*((archiveOppositeS (X:K[X]) (C (1+a))).eval
      (quadraticDoubleSample b z)).coeff 5=f d := by
  let p := C ((2:K)^18)*((archiveOppositeS (X:K[X]) (C (1+a))).eval (quadraticDoubleSample b z))
  let Q := quadraticDoubleScaledTensor t u v 18 SymmetricSource.coefficients
  have eq : i38JetMk K 5 p=i38JetMap f 5 Q := by
    dsimp only [Q,p]
    rw [quadratic_double_scaled_tensor_map,ht,hu,hv,quadratic_double_width_six_scaled_read]
  have r := i38_jet_map_coeff f 5 p Q eq (5:Fin 6)
  change p.coeff 5=f (MonicCoefficientModel.coeff Q (5:Fin 6)) at r
  change MonicCoefficientModel.coeff Q (5:Fin 6)=d at fit
  rw [fit] at r
  simpa only [p,coeff_C_mul] using r

end Field

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
