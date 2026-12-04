module

public import RKCert.ReviewedNative.SDIRK8Split337Interpolation
public import RKCert.ReviewedNative.SDIRK8OriginalFrontClockNorm
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open IntegerPolyRootReplay.DiagonalGrid SmallProjectiveCubicCut Legendre KroneckerSource
open Legendre.Expressions DepthEight.MarkedCell
local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

/-- Specialize the diagonal while retaining the shared opening and a
separate front-clock variable. This is not a substitution of an actual
characteristic-zero diagonal into a finite field. -/
def collapseAt (z : ℤ) : F→Circuit
  | .atom f => intC (IntegerPolyRootReplay.eval f z)
  | .u | .v => Section3.variableC
  | .add f h => collapseAt z f ⊞ collapseAt z h
  | .sub f h => collapseAt z f ⊟ collapseAt z h
  | .mul f h => collapseAt z f ⊠ collapseAt z h

variable {R : Type*} [CommRing R]

theorem collapseAt_value (z : ℤ) (u x : R) (f : F) :
    Kronecker.value u x (collapseAt z f)=DiagonalGrid.read (z:R) u u f := by
  induction f with
  | atom a =>
    have h := Kronecker.map_horner (Int.castRingHom R) z a
    simpa only [collapseAt,intC_value,DiagonalGrid.read,Int.coe_castRingHom] using h
  | u | v => exact Section3.variable_value u x
  | add a b h i => exact congrArg₂ (fun a b:R=>a+b) h i
  | sub a b h i => exact congrArg₂ (fun a b:R=>a-b) h i
  | mul a b h i => exact congrArg₂ (fun a b:R=>a*b) h i

def rawAt (z : ℤ) : Circuit :=
  Section3.scalarC (intC z) Section3.variableC
    (collapseAt z (massF diagonal .u)) (collapseAt z FullFourth.qF₁) (collapseAt z FullFourth.qF₂)
    (fun i=>collapseAt z (pF false diagonal .u i)) (fun i=>collapseAt z (dF false diagonal .u i)) .y

theorem rawAt_polynomial (z : ℤ) (u : R) :
    Kronecker.value (C u) X (rawAt z)=FullFourth.raw (z:R) u u := by
  simp only [rawAt,Section3.scalar_value2,intC_value,Section3.variable_value,Kronecker.value,collapseAt_value,
    FullFourth.raw,FullFourth.read_map (Polynomial.C : R→+*Polynomial R) (z:R) u u,map_intCast]

theorem rawAt_value (z : ℤ) (u y : R) :
    Kronecker.value u y (rawAt z)=(FullFourth.raw (z:R) u u).eval y := by
  let e := Polynomial.evalRingHom y
  change _=e (FullFourth.raw (z:R) u u)
  rw [←rawAt_polynomial,Kronecker.map_value]
  simp only [e,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X]

def payCellAt (z : ℤ) (p : Cell) :=
  panelC Section3.variableC (fun j=>panelC Section3.variableC (fun i=>intC (IntegerPolyRootReplay.eval (p j i) z)))
def payBlockAt (z : ℤ) (p : Fin 3→Fin 3→Cell) : NineCells Circuit := fun i j=>
  if i=1 then payCellAt z (p 2 j) ⊟ payCellAt z (p 1 j) else payCellAt z (p i j)

theorem payCellAt_value (z : ℤ) (u x : R) (p : Cell) :
    Kronecker.value u x (payCellAt z p)=DepthEight.MarkedCell.value p (z:R) u u := by
  have h (a : ZP) : ((IntegerPolyRootReplay.eval a z:ℤ):R)=IntegerPolyRootReplay.eval a (z:R) := by
    simpa only [Int.coe_castRingHom] using Kronecker.map_horner (Int.castRingHom R) z a
  simp only [payCellAt,panelC,Kronecker.value,intC_value,Section3.variable_value,h,DepthEight.MarkedCell.value,panel]

theorem payBlockAt_value (z : ℤ) (u x : R) (p : Fin 3→Fin 3→Cell) :
    (fun i j=>Kronecker.value u x (payBlockAt z p i j))=intCells p (z:R) u u := by
  funext i j
  by_cases h : i=1 <;> simp only [payBlockAt,intCells,reflected,h,ite_true,ite_false,Kronecker.value,payCellAt_value]

def strictAt (z : ℤ) := fourC (minorC (payBlockAt z cellsStrict))
def mixedAt (z : ℤ) := fourC (polarC (payBlockAt z cellsMass) (payBlockAt z cellsStrict))

theorem strictAt_value (z : ℤ) (u x : R) :
    biValue u x (strictAt z)=integralRows (z:R) u u 0 := by
  change biValue u x (fourC (minorC (payBlockAt z cellsStrict)))=strictForm (intCells cellsStrict (z:R) u u)
  rw [four_minor,payBlockAt_value]

theorem mixedAt_value (z : ℤ) (u x : R) :
    biValue u x (mixedAt z)=integralRows (z:R) u u 1 := by
  change biValue u x (fourC (polarC (payBlockAt z cellsMass) (payBlockAt z cellsStrict)))=
    mixedForm (intCells cellsMass (z:R) u u) (intCells cellsStrict (z:R) u u)
  rw [four_polar,payBlockAt_value,payBlockAt_value]

def wedgeAt (z : ℤ) (r t : Bi Circuit) : Fin 3→Circuit :=
  ![r.zz ⊠ t.zx ⊟ t.zz ⊠ r.zx,
    intC z ⊠ (r.xz ⊠ t.zx ⊞ r.zz ⊠ t.xx ⊟ t.xz ⊠ r.zx ⊟ t.zz ⊠ r.xx),
    powC (intC z) 2 ⊠ (r.xz ⊠ t.xx ⊟ t.xz ⊠ r.xx)]

theorem wedgeAt_value (z : ℤ) (u x : R) (j : Fin 3) :
    Kronecker.value u x (wedgeAt z (strictAt z) (mixedAt z) j)=Section3.clockComponents (z:R) u u j := by
  have h (r t : Bi Circuit) :
      Kronecker.value u x (wedgeAt z r t j)=
      ![constant (biValue u x r) (biValue u x t),linear (z:R) (biValue u x r) (biValue u x t),
        square (z:R) (biValue u x r) (biValue u x t)] j := by
    fin_cases j <;> simp [wedgeAt,constant,linear,square,biValue,Kronecker.value,powC_value,intC_value]
  simpa only [strictAt_value,mixedAt_value,Section3.clockComponents] using h (strictAt z) (mixedAt z)

def evaluateY (v : ℤ) : Circuit→Packing.Expr
  | .atom f => .atom f
  | .y => .atom [v]
  | .add f h => .plus (evaluateY v f) (evaluateY v h)
  | .sub f h => .minus (evaluateY v f) (evaluateY v h)
  | .mul f h => .times (evaluateY v f) (evaluateY v h)

theorem evaluateY_value (v : ℤ) (u : R) (f : Circuit) :
    Packing.read u (evaluateY v f)=Kronecker.value u (v:R) f := by
  induction f with
  | atom a => rfl
  | y => simp only [evaluateY,Kronecker.value,Packing.read,IntegerPolyRootReplay.eval,mul_zero,add_zero]
  | add a b h i => exact congrArg₂ (fun a b:R=>a+b) h i
  | sub a b h i => exact congrArg₂ (fun a b:R=>a-b) h i
  | mul a b h i => exact congrArg₂ (fun a b:R=>a*b) h i

def rawSamples (z : ℤ) (j : Fin 7) : Packing.Expr := evaluateY (j.val:ℤ) (rawAt z)
def quadraticParts (z : ℤ) (j : Fin 3) : Packing.Expr := evaluateY 0 (wedgeAt z (strictAt z) (mixedAt z) j)
def nativeExpr (z : ℤ) : Packing.Expr :=
  Section3.normExpr (quadraticParts z 0) (quadraticParts z 1) (quadraticParts z 2)
    (recoveredCoefficient (rawSamples z))

/-- The *original*, uncancelled norm, with no cancellation of the quadratic's
leading coefficient and no expansion of the opening polynomial. -/
theorem nativeExpr_value {K : Type*} [Field K] (char : (337:K)=0) (z : ℤ) (u : K) :
    Packing.read u (nativeExpr z)=FullFourth.norm (z:K) u u := by
  have cr (j : Fin 7) : Packing.read u (rawSamples z j)=(FullFourth.raw (z:K) u u).eval (j.val:K) := by
    simpa only [rawSamples,evaluateY_value,Int.cast_natCast] using rawAt_value z u (j.val:K)
  have q (j : Fin 3) : Packing.read u (quadraticParts z j)=Section3.clockComponents (z:K) u u j := by
    simpa only [quadraticParts,evaluateY_value,Int.cast_zero] using wedgeAt_value z u 0 j
  have c0:=q (0:Fin 3)
  have c1:=q (1:Fin 3)
  have c2:=q (2:Fin 3)
  simp only [Section3.clockComponents] at c0 c1 c2
  change _=constant _ _ at c0
  change _=linear _ _ _ at c1
  change _=square _ _ _ at c2
  have cf:=recover_value char u (FullFourth.raw (z:K) u u) (FullFourth.raw_degree _ _ _) (rawSamples z) cr
  simp only [nativeExpr,Section3.normExpr,Packing.read,Section3.power_read,Section3.side_value,c0,c1,c2,cf,
    FullFourth.norm,QuadraticClockNorm.norm,QuadraticClockNorm.coord]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
