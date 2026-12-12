module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01Window

@[expose] public section

/-! A small straight-line expression used to compose checked
five-slot and three-slot windows. Mathematical interpretation
and finite-prefix evaluation are linked by structural induction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

inductive I38Expr (m : ℕ) where
  | lit (n : ℤ)
  | input (i : Fin m)
  | plus (x y : I38Expr m)
  | minus (x y : I38Expr m)
  | times (x y : I38Expr m)

variable {m : ℕ}

instance (n : ℕ) : OfNat (I38Expr m) n := ⟨I38Expr.lit (Int.ofNat n)⟩
instance : Add (I38Expr m) := ⟨I38Expr.plus⟩
instance : Sub (I38Expr m) := ⟨I38Expr.minus⟩
instance : Mul (I38Expr m) := ⟨I38Expr.times⟩
instance : Neg (I38Expr m) := ⟨fun x=>(0:I38Expr m)-x⟩

def i38Pow (x : I38Expr m) : ℕ→I38Expr m
  | 0=>1
  | n+1=>i38Pow x n*x

instance : Pow (I38Expr m) ℕ := ⟨i38Pow⟩

def i38ExprRead {R : Type*} [CommRing R] (env : Fin m→R) : I38Expr m→R
  | .lit n=>(n:R)
  | .input i=>env i
  | .plus p q=>i38ExprRead env p+i38ExprRead env q
  | .minus p q=>i38ExprRead env p-i38ExprRead env q
  | .times p q=>i38ExprRead env p*i38ExprRead env q

def i38ExprWindow (env : Fin m→A01Window) : I38Expr m→A01Window
  | .lit n=>a01WindowC (a01ScaledCast n)
  | .input i=>env i
  | .plus p q=>a01WindowAdd (i38ExprWindow env p) (i38ExprWindow env q)
  | .minus p q=>a01WindowSub (i38ExprWindow env p) (i38ExprWindow env q)
  | .times p q=>a01WindowMul (i38ExprWindow env p) (i38ExprWindow env q)

variable {R : Type*} [CommRing R]

@[simp] theorem i38_read_lit (env : Fin m→R) (k : ℤ) :
    i38ExprRead env (.lit k)=(k:R) := rfl

@[simp] theorem i38_read_input (env : Fin m→R) (i : Fin m) :
    i38ExprRead env (.input i)=env i := rfl

@[simp] theorem i38_read_ofNat (env : Fin m→R) (n : ℕ) :
    i38ExprRead env (OfNat.ofNat n : I38Expr m)=(n:R) := by
  change ((n:ℤ):R)=(n:R)
  exact Int.cast_natCast n

@[simp] theorem i38_read_add (env : Fin m→R) (p q : I38Expr m) :
    i38ExprRead env (p+q)=i38ExprRead env p+i38ExprRead env q := rfl

@[simp] theorem i38_read_sub (env : Fin m→R) (p q : I38Expr m) :
    i38ExprRead env (p-q)=i38ExprRead env p-i38ExprRead env q := rfl

@[simp] theorem i38_read_mul (env : Fin m→R) (p q : I38Expr m) :
    i38ExprRead env (p*q)=i38ExprRead env p*i38ExprRead env q := rfl

@[simp] theorem i38_read_neg (env : Fin m→R) (p : I38Expr m) :
    i38ExprRead env (-p)= -i38ExprRead env p := by
  change i38ExprRead env ((0:I38Expr m)-p)=_
  rw [i38_read_sub,i38_read_ofNat,Nat.cast_zero,zero_sub]

@[simp] theorem i38_read_pow (env : Fin m→R) (p : I38Expr m) (n : ℕ) :
    i38ExprRead env (p^n)=i38ExprRead env p^n := by
  induction n with
  | zero =>
    change i38ExprRead env (1:I38Expr m)=(i38ExprRead env p)^0
    rw [i38_read_ofNat,Nat.cast_one,pow_zero]
  | succ n ih =>
    change i38ExprRead env (p^n*p)=_
    rw [i38_read_mul,ih,pow_succ]

theorem i38_expr_window_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (n : ℕ)
    (env : Fin m→A01Window) (actual : Fin m→R[X])
    (fit : ∀ i,A01WindowFits a u w n (env i) (actual i)) (p : I38Expr m) :
    A01WindowFits a u w n (i38ExprWindow env p) (i38ExprRead actual p) := by
  induction p with
  | lit k =>
    have h:=a01_window_const_fits a u w n (a01ScaledCast k)
    change A01WindowFits a u w n (a01WindowC (a01ScaledCast k)) (k:R[X])
    simpa only [a01_unit_read_cast,map_intCast] using h
  | input i => exact fit i
  | plus p q hp hq => exact a01_window_add_fits a u w inverse clean cubic hp hq
  | minus p q hp hq => exact a01_window_sub_fits a u w inverse clean cubic hp hq
  | times p q hp hq => exact a01_window_mul_fits a u w inverse clean cubic hp hq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
