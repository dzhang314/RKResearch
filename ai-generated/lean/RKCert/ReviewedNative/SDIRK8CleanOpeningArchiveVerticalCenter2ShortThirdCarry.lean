module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedDeckRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! One new short pair only. Read the 01 left-push wedge with at
most degree thirteen over the already checked literal R₂. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def monoThird (n : ℤ) (k : ℕ) : Expr :=
  .atom (IntegerPolyRootReplay.shift [n] k)

private def h₀c : ℤ := 2*559^2*(559-1)
private def h₁c : ℤ := -2*559*(2*559-1)*(559-2)
private def h₂c : ℤ := 2*(559-1)^2*(559-2)

private def frontHopE : Fin 4→Expr :=
  ![monoThird (-h₀c) 3,monoThird (h₀c-h₁c) 2,monoThird (h₁c-h₂c) 1,monoThird h₂c 0]

private def hopBasisE (i j : Fin 4) : Expr :=
  monoThird (mass (i.val+1+j.val+1):ℤ) 0 ⊟ monoThird (mass (i.val+j.val+1):ℤ) 1

private def markBasisE (i j : Fin 4) : Expr :=
  monoThird ((i.val+1:ℕ)*(mass (i.val+1+j.val+1)):ℕ) 0

private def emptyBasisE (i j : Fin 4) : Expr :=
  monoThird (mass (i.val+j.val+1):ℤ) 0

private def leftThirdE (m : Fin 4→Fin 4→Expr) (j : Fin 4) : Expr :=
  frontHopE 0 ⊠ m 0 j ⊞ frontHopE 1 ⊠ m 1 j ⊞ frontHopE 2 ⊠ m 2 j ⊞ frontHopE 3 ⊠ m 3 j

private def thirdCoordE (m : Fin 4→Fin 4→Expr) : Expr :=
  (monoThird 64 4 ⊠ .atom [507,467,421]) ⊠
    (leftThirdE hopBasisE 0 ⊠ leftThirdE m 1 ⊟ leftThirdE hopBasisE 1 ⊠ leftThirdE m 0)

private theorem short_third_x_checked :
    checkLiteralClockCarry (thirdCoordE markBasisE) 11 [566,848,674]=true := by decide

private theorem short_third_z_checked :
    checkLiteralClockCarry (thirdCoordE emptyBasisE) 11 [576,437,358]=true := by decide

variable {R : Type*} [CommRing R]

private theorem third_mono_read (x : R) (r : ℤ) (k : ℕ) :
    Packing.read x (monoThird r k)=(r:R)*x^k := by
  simp only [monoThird,Packing.read,eval_shift,IntegerPolyRootReplay.eval,mul_zero,add_zero,mul_comm]

private theorem front_third_read (x : R) :
    (fun i=>Packing.read x (frontHopE i))=rearHop x (559:R) := by
  funext i
  fin_cases i <;>
    simp [frontHopE,third_mono_read,rearHop,a0,a1,a2,h₀c,h₁c,h₂c,Int.cast_ofNat] <;> ring

private theorem hop_basis_read (x : R) :
    (fun i j=>Packing.read x (hopBasisE i j))=wordBasis x [none] := by
  funext i j
  simp only [hopBasisE,Packing.read,third_mono_read,Int.cast_natCast,pow_zero,pow_one,mul_one,
    wordBasis,List.map_cons,List.map_nil,affine,readTerminal,basisMoment]
  ring

private theorem mark_basis_read (x : R) :
    (fun i j=>Packing.read x (markBasisE i j))=wordBasis x [some 0] := by
  funext i j
  simp only [markBasisE,third_mono_read,Int.cast_natCast,pow_zero,mul_one,
    wordBasis,List.map_cons,List.map_nil,affine,readTerminal,basisMoment,zero_mul,sub_zero]
  exact Nat.cast_mul _ _

private theorem empty_basis_read (x : R) :
    (fun i j=>Packing.read x (emptyBasisE i j))=wordBasis x [] := by
  funext i j
  simp only [emptyBasisE,third_mono_read,Int.cast_natCast,pow_zero,mul_one,wordBasis,List.map_nil,
    readTerminal,basisMoment]

private theorem left_third_read (x : R) (m : Fin 4→Fin 4→Expr) (j : Fin 4) :
    Packing.read x (leftThirdE m j)=leftPush (fun i k=>Packing.read x (m i k)) (rearHop x 559) j := by
  change leftPush (fun i k=>Packing.read x (m i k)) (fun i=>Packing.read x (frontHopE i)) j=_
  rw [front_third_read]

private theorem third_coord_read (f : PointField→+*R) (x : R) (root : centerTwoCubic (559:R) x=0)
    (m : Fin 4→Fin 4→Expr) (w : List (Option R))
    (hm : (fun i j=>Packing.read x (m i j))=wordBasis x w) :
    Packing.read x (thirdCoordE m)=
      (64*x^4*archiveRawNormalizedR x (559:R) (2:R) 2)*
        wedge (leftPush (wordBasis x [none]) (rearHop x (559:R)))
          (leftPush (wordBasis x w) (rearHop x (559:R))) 0 1 := by
  change (Packing.read x (monoThird 64 4)*IntegerPolyRootReplay.eval [507,467,421] x)*
    (Packing.read x (leftThirdE hopBasisE 0)*Packing.read x (leftThirdE m 1)-
      Packing.read x (leftThirdE hopBasisE 1)*Packing.read x (leftThirdE m 0))=_
  simp only [third_mono_read,←(literal_clock_raw_R23 f x root).1,left_third_read,hop_basis_read,hm,
    Int.cast_ofNat,wedge]

/-- This pair is read from the actual cleared deck on the literal
cubic, not from the earlier (different) degree-27 quotient. -/
theorem literal_short_third_pair_carry (f : PointField→+*R) (x : R)
    (root : centerTwoCubic (559:R) x=0) :
    shortThirdPair x (559:R) (archiveRawNormalizedR x (559:R) (2:R) 2)=
      ⟨IntegerPolyRootReplay.eval [566,848,674] x,IntegerPolyRootReplay.eval [576,437,358] x⟩ := by
  have a:=read_checked_literal_clock f x root short_third_x_checked
  have b:=read_checked_literal_clock f x root short_third_z_checked
  rw [third_coord_read f x root markBasisE [some 0] (mark_basis_read x)] at a
  rw [third_coord_read f x root emptyBasisE [] (empty_basis_read x)] at b
  exact congrArg₂ (fun u v : R=>(⟨u,v⟩ : Pair R)) a b

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
