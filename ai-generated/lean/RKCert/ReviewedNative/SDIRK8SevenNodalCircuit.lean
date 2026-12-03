module

public import RKCert.ReviewedNative.ScaledNodalQuadrature
public import RKCert.ReviewedNative.OmittedCubicNorm
public import RKCert.ReviewedNative.SDIRK8FortyTwoClockData
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

def slots : List (Fin 5) := [0,1,2,3,4]
def ordinaryE (i : Fin 5) : Expr := .minus (.atom [carrierScale]) (.atom (clockNum i))
def ordinary {K : Type*} [Field K] (g : K) (i : Fin 5) := (carrierScale:K)-eval (clockNum i) g
def integrals : List (Fin 5)→ℕ→Expr
  | [], k => .atom [ScaledNodalQuadrature.weight k]
  | i::xs, k => .minus (.coeff carrierScale (integrals xs (k+1))) (.times (ordinaryE i) (integrals xs k))

theorem integrals_read {K : Type*} [Field K] (g : K) (vs : List (Fin 5)) (k : ℕ) :
    Packing.read g (integrals vs k)=ScaledNodalQuadrature.read (carrierScale:K)
      (fun j=>(ScaledNodalQuadrature.weight j:K)) (vs.map (ordinary g)) k := by
  induction vs generalizing k with
  | nil => simp [integrals,Packing.read,eval,ScaledNodalQuadrature.read]
  | cons i xs ih =>
    simp only [integrals,List.map_cons,ScaledNodalQuadrature.read,ordinaryE,
      Packing.read,eval,mul_zero,add_zero,ordinary,ih]

def G : Expr := .atom [0,1]
def q0 : Expr := .plus (.minus (integrals slots 2) (.coeff 8 (.times G (integrals slots 1))))
    (.coeff 10 (.times (.times G G) (integrals slots 0)))
def q1 : Expr := .minus (.times G (integrals slots 1)) (.coeff 7 (.times (.times G G) (integrals slots 0)))
def q2 : Expr := .times (.times G G) (integrals slots 0)

def normE (a b c : Expr) : Expr :=
  let lin:=(fun (v : Int) (x y z : Expr)=>Expr.coeff v (.times (.times x y) z))
  let u:=Expr.plus (.plus (lin 1 a a a) (lin 6 a a b)) (.plus (lin 30 a a c) (lin 3 a b b))
  let v:=Expr.plus (.plus (lin 30 a b c) (lin 57 a c c)) (.plus (lin (-4) b b b) (lin (-24) b b c))
  .plus (.plus u v) (.plus (lin (-12) b c c) (lin 16 c c c))

theorem normE_read {K : Type*} [Field K] (g : K) (a b c : Expr) :
    Packing.read g (normE a b c)=OmittedCubicNorm.norm (Packing.read g a) (Packing.read g b) (Packing.read g c) := by
  simp only [normE,Packing.read,OmittedCubicNorm.norm]
  push_cast
  ring

theorem original_q {K I : Type*} [Field K] [Fintype I] (g z : K) {b c : I→K}
    (quad : HasQuadratureOrder 8 b c)
    (support : ∀ i,b i≠0 → c i^2-(8-z)*g*c i+(z^2-7*z+10)*g^2=0 ∨
      (carrierScale:K)*c i∈slots.map (ordinary g)) :
    Packing.read g q0+Packing.read g q1*z+Packing.read g q2*z^2=0 := by
  have zero:=ScaledNodalQuadrature.quadratic_nodal quad (carrierScale:K) ((8-z)*g)
    ((z^2-7*z+10)*g^2) (slots.map (ordinary g)) (by rw [List.length_map];rfl) support
  dsimp only at zero
  simp only [q0,q1,q2,Packing.read,G,eval,Int.cast_zero,Int.cast_one,
    mul_zero,add_zero,mul_one,zero_add,integrals_read]
  push_cast
  linear_combination zero

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
