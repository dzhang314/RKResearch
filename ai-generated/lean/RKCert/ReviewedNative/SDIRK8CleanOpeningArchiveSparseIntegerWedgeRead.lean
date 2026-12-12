module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveIntegerWedgeInputs
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar reads of the actual exterior pencil. An optional
single upper slot avoids summing any structurally zero right
kernel entries. The first three signed cofactors are the only
consumers; no dense incidence determinant is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveIntegerWedge
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (cofactors)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

abbrev ExprKernel := Fin 4→Fin 4→Expr
abbrev UpperSlot := Option (Fin 4×Fin 4)

def readKernel {R : Type*} [CommRing R] (g : R) (p : ExprKernel) : Kernels R :=
  fun i j=>Packing.read g (p i j)

variable {R : Type*} [CommRing R]

/-- Only upper entries enter the real contraction. `none` asks to
read all six slots and does not impose any hypothesis. -/
def HasUpperSupport (q : Kernels R) (atMost : UpperSlot) : Prop :=
  match atMost with
  | none=>True
  | some (k,l)=>∀ m : Kernels R,
      ExteriorPencil.contract (fun i j=>m i j*q i j)=m k l*q k l

def sumUpper (p : ExprKernel) : Expr :=
  p 0 1⊞p 0 2⊞p 0 3⊞p 1 2⊞p 1 3⊞p 2 3

private theorem read_sum_upper (g : R) (p : ExprKernel) :
    Packing.read g (sumUpper p)=ExteriorPencil.contract (readKernel g p) := rfl

def innerExpr (q : ExprKernel) (atMost : UpperSlot) (t : ExprKernel) : Expr :=
  match atMost with
  | none=>sumUpper (fun k l=>t k l⊠q k l)
  | some (k,l)=>t k l⊠q k l

private theorem read_inner_expr (g : R) (q : ExprKernel) (atMost : UpperSlot)
    (h : HasUpperSupport (readKernel g q) atMost) (t : ExprKernel) :
    Packing.read g (innerExpr q atMost t)=
      ExteriorPencil.contract (fun k l=>Packing.read g (t k l)*Packing.read g (q k l)) := by
  cases atMost with
  | none=>rfl
  | some loc=>
    obtain ⟨k,l⟩:=loc
    exact (h (readKernel g t)).symm

def wedgeExpr (m : ExprKernel) (i j k l : Fin 4) : Expr :=
  m i k⊠m j l ⊟ m i l⊠m j k

def mixedExpr (m t : ExprKernel) (i j k l : Fin 4) : Expr :=
  (m i k⊠t j l⊞t i k⊠m j l) ⊟ (m i l⊠t j k⊞t i l⊠m j k)

private def mixed (m t : Kernels R) (i j k l : Fin 4) : R :=
  m i k*t j l+t i k*m j l-(m i l*t j k+t i l*m j k)

private theorem polar_contract (m t p q : Kernels R) :
    exteriorPolar m t p q=ExteriorPencil.contract (fun i j=>p i j*
      ExteriorPencil.contract (fun k l=>mixed m t i j k l*q k l)) := by
  have row (i j : Fin 4) :
      pairPush (addKernel m t) q i j-pairPush m q i j-pairPush t q i j=
        ExteriorPencil.contract (fun k l=>mixed m t i j k l*q k l) := by
    simp only [pairPush,ExteriorPencil.contract,wedge,addKernel,mixed]
    ring
  calc
    _=ExteriorPencil.contract (fun i j=>p i j*
        (pairPush (addKernel m t) q i j-pairPush m q i j-pairPush t q i j)) := by
      simp only [exteriorPolar,exteriorValue,ExteriorPencil.contract]
      ring
    _=_ := by simp only [row]

def exteriorExpr (m p q : ExprKernel) (atMost : UpperSlot) : Expr :=
  sumUpper (fun i j=>p i j⊠innerExpr q atMost (wedgeExpr m i j))

def polarExpr (m t p q : ExprKernel) (atMost : UpperSlot) : Expr :=
  sumUpper (fun i j=>p i j⊠innerExpr q atMost (mixedExpr m t i j))

private theorem read_exterior_expr (g : R) (m p q : ExprKernel) (atMost : UpperSlot)
    (h : HasUpperSupport (readKernel g q) atMost) :
    Packing.read g (exteriorExpr m p q atMost)=
      exteriorValue (readKernel g m) (readKernel g p) (readKernel g q) := by
  rw [exteriorExpr,read_sum_upper,exteriorValue]
  apply congrArg (ExteriorPencil.contract : Kernels R→R)
  funext i j
  exact congrArg (fun v : R=>Packing.read g (p i j)*v)
    (read_inner_expr g q atMost h (wedgeExpr m i j))

private theorem read_polar_expr (g : R) (m t p q : ExprKernel) (atMost : UpperSlot)
    (h : HasUpperSupport (readKernel g q) atMost) :
    Packing.read g (polarExpr m t p q atMost)=
      exteriorPolar (readKernel g m) (readKernel g t) (readKernel g p) (readKernel g q) := by
  rw [polarExpr,read_sum_upper,polar_contract]
  apply congrArg (ExteriorPencil.contract : Kernels R→R)
  funext i j
  exact congrArg (fun v : R=>Packing.read g (p i j)*v)
    (read_inner_expr g q atMost h (mixedExpr m t i j))

def readColumn (g : R) (p : Segre.Col Expr) : Segre.Col R :=
  ⟨Packing.read g p.a,Packing.read g p.b,Packing.read g p.c⟩

def YExpr (p q : ExprKernel) (atMost : UpperSlot) : Segre.Col Expr :=
  let m:=wordExpr 0
  let t:=wordExpr 1
  let l:=wordExpr 2
  ⟨exteriorExpr t p q atMost,polarExpr m t p q atMost,polarExpr l t p q atMost⟩

theorem read_Y_expr (g : R) (p q : ExprKernel) (atMost : UpperSlot)
    (h : HasUpperSupport (readKernel g q) atMost) :
    readColumn g (YExpr p q atMost)=Y g (readKernel g p) (readKernel g q) := by
  have words (b : Fin 3) : readKernel g (wordExpr b)=wordBasis g (wordKind b) := by
    funext i j
    exact read_word_expr g b i j
  simp only [readColumn,YExpr,read_exterior_expr g _ _ q atMost h,
    read_polar_expr g _ _ _ q atMost h,words,wordKind,Y]
  rfl

def negColumn (p : Segre.Col Expr) : Segre.Col Expr :=
  ⟨.coeff (-1) p.a,.coeff (-1) p.b,.coeff (-1) p.c⟩

private theorem read_neg_column (g : R) (p : Segre.Col Expr) :
    readColumn g (negColumn p)=scale (-1) (readColumn g p) := by
  simp only [readColumn,negColumn,Packing.read,Int.cast_neg,Int.cast_one,
    _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale]

def columnExpr (u v : ℤ) (j w : UpperSlot) : Fin 4→Segre.Col Expr :=
  let lp:=headExpr false u
  let lq:=headExpr true u
  let rp:=headExpr false v
  let rq:=headExpr true v
  ![YExpr lp rp j,negColumn (YExpr lq rp j),negColumn (YExpr lp rq w),YExpr lq rq w]

theorem read_column_expr (g : R) (u v : ℤ) (j w : UpperSlot)
    (hj : HasUpperSupport (J g (v:R)) j) (hw : HasUpperSupport (W g (v:R)) w) (i : Fin 4) :
    readColumn g (columnExpr u v j w i)=normalized g (u:R) (v:R) i := by
  have heads (b : Bool) (a : ℤ) : readKernel g (headExpr b a)=headKernel b g (a:R) := by
    funext i j
    exact read_head_expr g a b i j
  have each (a b : Bool) (s : UpperSlot) (h : HasUpperSupport (headKernel b g (v:R)) s) :
      readColumn g (YExpr (headExpr a u) (headExpr b v) s)=
        Y g (headKernel a g (u:R)) (headKernel b g (v:R)) := by
    have e : HasUpperSupport (readKernel g (headExpr b v)) s := by rwa [heads]
    simp only [read_Y_expr g _ _ _ e,heads]
  have h₀ : HasUpperSupport (headKernel false g (v:R)) j := hj
  have h₁ : HasUpperSupport (headKernel true g (v:R)) w := hw
  fin_cases i
  · exact each false false j h₀
  · change readColumn g (negColumn (YExpr (headExpr true u) (headExpr false v) j))=_
    rw [read_neg_column]
    exact congrArg (fun c : Segre.Col R=>
      _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (-1) c) (each true false j h₀)
  · change readColumn g (negColumn (YExpr (headExpr false u) (headExpr true v) w))=_
    rw [read_neg_column]
    exact congrArg (fun c : Segre.Col R=>
      _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale (-1) c) (each false true w h₁)
  · exact each true true w h₁

def determinantExpr (a b c : Segre.Col Expr) : Expr :=
  (a.a⊠(b.b⊠c.c⊟b.c⊠c.b) ⊟ b.a⊠(a.b⊠c.c⊟a.c⊠c.b)) ⊞ c.a⊠(a.b⊠b.c⊟a.c⊠b.b)

private theorem read_determinant_expr (g : R) (a b c : Segre.Col Expr) :
    Packing.read g (determinantExpr a b c)=Segre.det (readColumn g a) (readColumn g b) (readColumn g c) := rfl

/-- The three cofactors occurring in the ordinary center minor.
The unused fourth cofactor is not computed. -/
def firstThreeExpr (u v : ℤ) (j w : UpperSlot) : Fin 3→Expr :=
  let c:=columnExpr u v j w
  ![determinantExpr (c 1) (c 2) (c 3),
    .coeff (-1) (determinantExpr (c 0) (c 2) (c 3)),
    determinantExpr (c 0) (c 1) (c 3)]

theorem read_first_three (g : R) (u v : ℤ) (j w : UpperSlot)
    (hj : HasUpperSupport (J g (v:R)) j) (hw : HasUpperSupport (W g (v:R)) w) (i : Fin 3) :
    Packing.read g (firstThreeExpr u v j w i)=archiveRawNormalizedR g (u:R) (v:R) i.castSucc := by
  let c:=columnExpr u v j w
  let X:=normalized g (u:R) (v:R)
  have hc (k : Fin 4) : readColumn g (c k)=X k := read_column_expr g u v j w hj hw k
  fin_cases i
  · change Packing.read g (determinantExpr (c 1) (c 2) (c 3))=Segre.det (X 1) (X 2) (X 3)
    simp only [read_determinant_expr,hc]
  · change ((-1:ℤ):R)*Packing.read g (determinantExpr (c 0) (c 2) (c 3))=
      -Segre.det (X 0) (X 2) (X 3)
    simp only [read_determinant_expr,hc,Int.cast_neg,Int.cast_one,neg_one_mul]
  · change Packing.read g (determinantExpr (c 0) (c 1) (c 3))=Segre.det (X 0) (X 1) (X 3)
    simp only [read_determinant_expr,hc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveIntegerWedge
