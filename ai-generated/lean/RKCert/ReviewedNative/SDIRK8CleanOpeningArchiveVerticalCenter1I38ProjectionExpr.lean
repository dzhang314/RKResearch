module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ExprWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01PairProjection
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMomentTables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual normalized column projection through the same
three short I/C/N moment tables and the same two exterior legs.
This module constructs no numerical coefficient or cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {m : ℕ} {R : Type*} [CommRing R]

def i38JLegs (g u : I38Expr m) : Bool→Fin 4→I38Expr m
  | false=>![-g^3,3*g^2,-3*g,1]
  | true=>![g^2*(u-1),g*(3-2*u),u-2,0]

def i38HeadLeg (g u : I38Expr m) : Fin 4→I38Expr m :=
  ![2*g^2*u^2*(u-1),-2*g*u*(2*u-1)*(u-2),2*(u-1)^2*(u-2),0]

def i38HopLeg (g : I38Expr m) (h : Fin 4→I38Expr m) : Fin 4→I38Expr m :=
  ![-g*h 0,h 0-g*h 1,h 1-g*h 2,h 2]

def i38WLegs (g u : I38Expr m) : Bool→Fin 4→I38Expr m
  | false=>i38HopLeg g (i38HeadLeg g u)
  | true=>i38HeadLeg g u

def i38Kernel (g : I38Expr m) (kind : MomentSlot) (i j : Fin 4) : I38Expr m :=
  let M:=I38Expr.lit (mass (i.val+j.val+1):ℤ)
  let N:=I38Expr.lit (mass ((i.val+1)+j.val+1):ℤ)
  match kind with
  | .mass=>M
  | .clock=>I38Expr.lit ((i.val+1:ℕ):ℤ)*N
  | .strict=>N-g*M

def i38Dot (p q : Fin 4→I38Expr m) : I38Expr m :=
  p 0*q 0+p 1*q 1+p 2*q 2+p 3*q 3

def i38MomentTable (g : I38Expr m) (kind : MomentSlot)
    (f p : Bool→Fin 4→I38Expr m) (i j : Bool) : I38Expr m :=
  i38Dot (p i) (fun k=>i38Dot (f j) (fun l=>i38Kernel g kind l k))

def i38DetTwo (t : Bool→Bool→I38Expr m) : I38Expr m :=
  t false false*t true true-t false true*t true false

def i38Polar (m₀ t : Bool→Bool→I38Expr m) : I38Expr m :=
  m₀ false false*t true true+t false false*m₀ true true-
    m₀ false true*t true false-t false true*m₀ true false

def i38Projection (g : I38Expr m) (f p : Bool→Fin 4→I38Expr m) : Segre.Col (I38Expr m) :=
  let M:=i38MomentTable g .mass f p
  let T:=i38MomentTable g .strict f p
  let K:=i38MomentTable g .clock f p
  ⟨i38DetTwo T,i38Polar M T,i38Polar K T⟩

def i38ColumnRead (env : Fin m→R) (p : Segre.Col (I38Expr m)) : Segre.Col R :=
  ⟨i38ExprRead env p.a,i38ExprRead env p.b,i38ExprRead env p.c⟩

theorem i38_J_legs_read (env : Fin m→R) (g u : I38Expr m) :
    (fun j k=>i38ExprRead env (i38JLegs g u j k))=
      a01PairVectors (baseHop (i38ExprRead env g)) (reducedClock (i38ExprRead env g) (i38ExprRead env u)) := by
  funext j k
  cases j <;> fin_cases k <;> simp [i38JLegs,a01PairVectors,baseHop,reducedClock,
    i38_read_ofNat env 0,i38_read_ofNat env 1,i38_read_ofNat env 2,i38_read_ofNat env 3]

theorem i38_W_legs_read (env : Fin m→R) (g u : I38Expr m) :
    (fun j k=>i38ExprRead env (i38WLegs g u j k))=
      a01PairVectors (rearHop (i38ExprRead env g) (i38ExprRead env u))
        (rearHead (i38ExprRead env g) (i38ExprRead env u)) := by
  funext j k
  cases j <;> fin_cases k <;> simp [i38WLegs,i38HopLeg,i38HeadLeg,a01PairVectors,
    rearHop,rearHead,a0,a1,a2,i38_read_ofNat env 0,i38_read_ofNat env 1,
    i38_read_ofNat env 2] <;> ring

private theorem i38_kernel_read (env : Fin m→R) (g : I38Expr m) (kind : MomentSlot) (i j : Fin 4) :
    i38ExprRead env (i38Kernel g kind i j)=
      historicalKernel (i38ExprRead env g) kind i j := by
  cases kind <;> simp [i38Kernel,historicalKernel]

private theorem i38_dot_read (env : Fin m→R) (p q : Fin 4→I38Expr m) :
    i38ExprRead env (i38Dot p q)=
      dotFour (fun i=>i38ExprRead env (p i)) (fun i=>i38ExprRead env (q i)) := by
  simp [i38Dot,dotFour]

/-- Booleans keep the stock pair-table orientation: rear index
first and front index second. -/
theorem i38_moment_table_read (env : Fin m→R) (g : I38Expr m) (kind : MomentSlot)
    (f p : Bool→Fin 4→I38Expr m) (i j : Bool) :
    i38ExprRead env (i38MomentTable g kind f p i j)=
      a01PairTable (i38ExprRead env g) (historicalWord kind)
        (fun b k=>i38ExprRead env (f b k)) (fun b k=>i38ExprRead env (p b k)) i j := by
  simp only [i38MomentTable,i38_dot_read,i38_kernel_read,historical_kernel_word,
    a01PairTable]
  rfl

/-- Two successive 2×2 projections give the exact stock Y column. -/
theorem i38_projection_read (env : Fin m→R) (g : I38Expr m) (f p : Bool→Fin 4→I38Expr m) :
    i38ColumnRead env (i38Projection g f p)=
      a01PairProjection (i38ExprRead env g)
        (fun b k=>i38ExprRead env (f b k)) (fun b k=>i38ExprRead env (p b k)) := by
  simp only [i38ColumnRead,i38Projection,i38DetTwo,i38Polar,i38_read_add,i38_read_sub,i38_read_mul,
    i38_moment_table_read,historicalWord,a01PairProjection,a01Triple,detTwo,polar]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
