module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalar
public import RKCert.ReviewedNative.IntegerPackedExprEquality
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! One actual projected W tangent coordinate with stock exact
packed carries instead of nested quotient-model reduction. Only the
three short remainders are recorded. The decoder is used as an
untrusted candidate generator; the packed equality and independent
bound prove the result. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Coefficients NormalizedTable
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def literalClock : ZP := [551,229,35,1]
private def shortTwo : ZP := [507,467,421]
private def shortThree : ZP := [760,667,731]
def projectedWACoeffs : ZP := [1008,156,284]

/-- Large enough for the candidate computation. Soundness does not
depend on the choice of this radix or the correctness of rounding. -/
private def carryRadix : ℕ := 7588550360256754183279148073529370729071901715047420004889892225542594864082845696 -- 2^272; literal for stock kernel reduction

private def clockRhs (e : Expr) (slots : ℕ) (target : ZP) : Expr :=
  let B:ℤ:=carryRadix
  let v:=Packing.read B e
  let m:=IntegerPolyRootReplay.eval literalClock B
  let packedQ:=(v+m/2)/m
  let qList:=signedDigits carryRadix slots packedQ
  let q : Expr :=
    if slots=23 then
      let B8:=B^8
      let h₁:=(packedQ+B8/2)/B8
      let h₂:=(h₁+B8/2)/B8
      let x8 := Expr.atom (IntegerPolyRootReplay.shift [1] 8)
      .atom (signedDigits carryRadix 8 packedQ) ⊞
        x8 ⊠ (.atom (signedDigits carryRadix 8 h₁) ⊞ x8 ⊠ .atom (signedDigits carryRadix 7 h₂))
    else .atom qList
  let qAtBase:=if slots=23 then packedQ else IntegerPolyRootReplay.eval qList B
  let r:=signedDigits carryRadix 3 (v-m*qAtBase)
  .atom target ⊞ (.atom literalClock ⊠ q ⊞ .coeff 1031 (.atom (r.map (fun c=>c/1031))))

private def carryCheck (e : Expr) (slots : ℕ) (target : ZP) : Bool :=
  let w:=clockRhs e slots target
  equalCheck (Packing.bound e+Packing.bound w+1) e w

variable {R : Type*} [CommRing R]

private theorem literal_clock_root (f : PointField→+*R) (a : R)
    (h : centerTwoCubic (559:R) a=0) :
    IntegerPolyRootReplay.eval literalClock a=0 := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have e : (502:R)*centerTwoCubic (559:R) a=IntegerPolyRootReplay.eval literalClock a := by
    rw [center_two_cubic_mod_coeff f a]
    simp only [literalClock,IntegerPolyRootReplay.eval,Int.cast_ofNat,Int.cast_one,mul_zero,add_zero]
    linear_combination (463+289*a+259*a^2+409*a^3)*hp
  rw [h,mul_zero] at e
  exact e.symm

private theorem read_carry (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) {e : Expr} {slots : ℕ} {target : ZP}
    (ok : carryCheck e slots target=true) :
    Packing.read a e=IntegerPolyRootReplay.eval target a := by
  let w:=clockRhs e slots target
  have exactCheck : equalCheck (Packing.bound e+Packing.bound w+1) e w=true := ok
  have paid := eq_of_packed a exactCheck
  simpa only [w,clockRhs,Packing.read,literal_clock_root f a root,prime_int_zero f,zero_mul,add_zero]
    using paid

private theorem short_r2_check : carryCheck (.atom r2Residue) 23 shortTwo=true := by decide
private theorem short_r3_check : carryCheck (.atom r3Residue) 23 shortThree=true := by decide

private def monoE (c : ℤ) (k : ℕ) : Expr :=
  .atom (IntegerPolyRootReplay.shift [c] k)

private theorem read_mono (g : R) (c : ℤ) (k : ℕ) :
    Packing.read g (monoE c k)=(c:R)*g^k := by
  rw [monoE,Packing.read, eval_shift]
  simp [IntegerPolyRootReplay.eval,mul_comm]

private def wedgeE (p q : Fin 4→Expr) (i j : Fin 4) : Expr :=
  p i⊠q j⊟p j⊠q i

private theorem read_wedge (g : R) (p q : Fin 4→Expr) (i j : Fin 4) :
    Packing.read g (wedgeE p q i j)=
      wedge (fun k=>Packing.read g (p k)) (fun k=>Packing.read g (q k)) i j := rfl

private def kJ0 : Fin 4→Expr := ![monoE (-1) 3,monoE 3 2,monoE (-3) 1,monoE 1 0]
private def kJ1 : Fin 4→Expr := ![monoE 558 2,monoE (-1115) 1,monoE 557 0,monoE 0 0]

private theorem read_J0 (g : R) (i : Fin 4) :
    Packing.read g (kJ0 i)=baseHop g i := by
  fin_cases i <;> simp [kJ0,baseHop,read_mono]

private theorem read_J1 (g : R) (i : Fin 4) :
    Packing.read g (kJ1 i)=reducedClock g (559:R) i := by
  fin_cases i <;> simp [kJ1,reducedClock,read_mono] <;> ring

private def kW0 : Fin 4→Expr :=
  ![monoE (2*559^2*(559-1)) 2,monoE (-2*559*(2*559-1)*(559-2)) 1,
    monoE (2*(559-1)^2*(559-2)) 0,monoE 0 0]

private def kW1 : Fin 4→Expr :=
  ![monoE (-1) 1⊠kW0 0,kW0 0⊟monoE 1 1⊠kW0 1,
    kW0 1⊟monoE 1 1⊠kW0 2,kW0 2]

private theorem read_W0 (g : R) (i : Fin 4) :
    Packing.read g (kW0 i)=rearHead g (559:R) i := by
  fin_cases i <;> simp [kW0,rearHead,read_mono,a0,a1,a2] <;> ring

private theorem read_W1 (g : R) (i : Fin 4) :
    Packing.read g (kW1 i)=rearHop g (559:R) i := by
  have e0 : Packing.read g (kW0 0)=a0 g (559:R) := read_W0 g 0
  have e1 : Packing.read g (kW0 1)=a1 g (559:R) := read_W0 g 1
  have e2 : Packing.read g (kW0 2)=a2 (559:R) := read_W0 g 2
  fin_cases i
  · change Packing.read g (monoE (-1) 1⊠kW0 0)=(-g)*a0 g (559:R)
    simp only [Packing.read,read_mono,pow_one,Int.cast_neg,Int.cast_one,neg_one_mul,e0]
  · change Packing.read g (kW0 0⊟monoE 1 1⊠kW0 1)=a0 g (559:R)-g*a1 g (559:R)
    simp only [Packing.read,read_mono,Int.cast_one,pow_one,one_mul,e0,e1]
  · change Packing.read g (kW0 1⊟monoE 1 1⊠kW0 2)=a1 g (559:R)-g*a2 (559:R)
    simp only [Packing.read,read_mono,Int.cast_one,pow_one,one_mul,e1,e2]
  · exact e2

private def projectedKernelE (i j : Fin 4) : Expr :=
  .atom shortTwo ⊠ .coeff 4 (wedgeE kJ0 kJ1 i j) ⊟
    .atom shortThree ⊠ wedgeE kW1 kW0 i j

private theorem read_kernel (g : R) (i j : Fin 4) :
    Packing.read g (projectedKernelE i j)=
      projectedWKernel g (559:R) (IntegerPolyRootReplay.eval shortTwo g)
        (IntegerPolyRootReplay.eval shortThree g) i j := by
  change Packing.read g (projectedKernelE i j)=
    IntegerPolyRootReplay.eval shortTwo g*J g (559:R) i j-
      IntegerPolyRootReplay.eval shortThree g*W g (559:R) i j
  simp only [projectedKernelE,Packing.read,read_wedge,read_J0,read_J1,read_W0,read_W1,
    Int.cast_ofNat,J,W,view,scaleKernel]

private def wordE (i j : Fin 4) : Expr :=
  .atom [((mass (i.val+j.val+2):ℕ):ℤ),-((mass (i.val+j.val+1):ℕ):ℤ)]

private theorem read_word (g : R) (i j : Fin 4) :
    Packing.read g (wordE i j)=wordBasis g [none] i j := by
  have k : i.val+1+j.val+1=i.val+j.val+2 := by omega
  change Packing.read g (wordE i j)=
    (mass (i.val+1+j.val+1):R)-g*(mass (i.val+j.val+1):R)
  simp only [wordE,Packing.read,IntegerPolyRootReplay.eval,Int.cast_natCast,Int.cast_neg,
    mul_zero,add_zero,k]
  ring

private def contractE (p : Fin 4→Fin 4→Expr) : Expr :=
  p 0 1⊞p 0 2⊞p 0 3⊞p 1 2⊞p 1 3⊞p 2 3

private theorem read_contract (g : R) (p : Fin 4→Fin 4→Expr) :
    Packing.read g (contractE p)=ExteriorPencil.contract (fun i j=>Packing.read g (p i j)) := rfl

private def oneAExpr : Expr :=
  contractE (fun i j=>projectedKernelE i j⊠(
    wedgeE (wordE i) (wordE j) 0 2⊠monoE 96 3⊞
    wedgeE (wordE i) (wordE j) 0 3⊠monoE (-16) 2⊞
    wedgeE (wordE i) (wordE j) 1 2⊠monoE 16 2))

private theorem read_A (g : R) :
    Packing.read g oneAExpr=projectedWValueA g (559:R)
      (IntegerPolyRootReplay.eval shortTwo g) (IntegerPolyRootReplay.eval shortThree g) := by
  simp only [oneAExpr,read_contract,Packing.read,read_kernel,read_wedge,read_word,read_mono,
    Int.cast_ofNat,Int.cast_neg,projectedWValueA]

private theorem one_A_check : carryCheck oneAExpr 9 projectedWACoeffs=true := by decide

/-- Exactly one literal a-coordinate at the oriented clock root.
Neither a determinant nor the other projected coordinates are
computed by these three finite carry checks. -/
theorem actual_projected_W_a_carry {R : Type*} [CommRing R]
    (f : PointField→+*R) (a : R) (clean : (559:R)^2=1+2*559)
    (root : centerTwoCubic (559:R) a=0) :
    let r:=archiveRawNormalizedR a (559:R) (2:R)
    let k:=projectedWKernel a (559:R) (r 2) (r 3)
    ((Y (C a) (mapKernel C k) (W (C a) (rearVPoly R))).a).coeff 1=
      IntegerPolyRootReplay.eval projectedWACoeffs a := by
  have p : archiveRawNormalizedR a (559:R) (2:R) 2=IntegerPolyRootReplay.eval shortTwo a :=
    (actual_raw_R2_read f a).trans (read_carry f a root short_r2_check)
  have q : archiveRawNormalizedR a (559:R) (2:R) 3=IntegerPolyRootReplay.eval shortThree a :=
    (actual_raw_R3_read f a).trans (read_carry f a root short_r3_check)
  refine (actual_projected_W_coeff_a a (559:R) clean root).trans ?_
  rw [p,q,←read_A]
  exact read_carry f a root one_A_check

/-- Stable Boolean interface to the already checked literal-clock
carry. The implementation is opaque to ordinary imports; a proof
producer can use a private implementation import for computation. -/
@[no_expose] def checkLiteralClockCarry (e : Expr) (slots : ℕ) (target : ZP) : Bool :=
  carryCheck e slots target

/-- Soundness is still the stock exact packing check. No candidate
quotient or supplied residue is assumed to be correct. -/
theorem read_checked_literal_clock (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) {e : Expr} {slots : ℕ} {target : ZP}
    (ok : checkLiteralClockCarry e slots target=true) :
    Packing.read a e=IntegerPolyRootReplay.eval target a :=
  read_carry f a root ok

/-- The two short reductions used by the already accepted A.a check. -/
theorem literal_clock_raw_R23 (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) :
    archiveRawNormalizedR a (559:R) (2:R) 2=IntegerPolyRootReplay.eval [507,467,421] a ∧
      archiveRawNormalizedR a (559:R) (2:R) 3=IntegerPolyRootReplay.eval [760,667,731] a :=
  ⟨(actual_raw_R2_read f a).trans (read_carry f a root short_r2_check),
    (actual_raw_R3_read f a).trans (read_carry f a root short_r3_check)⟩

/-- Reuse the actual fixed front circuit; no other polar coordinate
is evaluated by exporting this expression. -/
@[no_expose] def literalClockProjectedKernelExpr (i j : Fin 4) : Expr :=
  projectedKernelE i j

theorem read_literal_clock_projected_kernel (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) (i j : Fin 4) :
    let r:=archiveRawNormalizedR a (559:R) (2:R)
    Packing.read a (literalClockProjectedKernelExpr i j)=
      projectedWKernel a (559:R) (r 2) (r 3) i j := by
  obtain ⟨r₂,r₃⟩:=literal_clock_raw_R23 f a root
  change Packing.read a (projectedKernelE i j)=
    projectedWKernel a (559:R) (archiveRawNormalizedR a (559:R) (2:R) 2)
      (archiveRawNormalizedR a (559:R) (2:R) 3) i j
  rw [r₂,r₃]
  exact read_kernel a i j

/-- The already checked affine one-hop word circuit. -/
@[no_expose] def literalClockHopExpr (i j : Fin 4) : Expr := wordE i j

theorem read_literal_clock_hop (g : R) (i j : Fin 4) :
    Packing.read g (literalClockHopExpr i j)=wordBasis g [none] i j :=
  read_word g i j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
