module
public import SDIRKSevenAAExceptionalActual
public import SDIRKSevenAAOneExceptionalTapeProgram
public import SDIRKSevenAACubicNormProgramSound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.FiniteFreeResidueLift
open scoped Matrix BigOperators

noncomputable section

section Program
variable {A R : Type*} [Arithmetic A] [CommRing R]
local instance : Arithmetic R := ringArith R
variable (g : ProgramMap A R)

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg
attribute [local simp] subR sub_eq_add_neg

theorem exceptionTapeRawD_read (j : Fin 2) (z u v : A) :
    g.f (exceptionTapeRawD j z u v)=aaRawD j (g.f z) (g.f u) (g.f v) := by
  simp [exceptionTapeRawD,exceptionTapeDet3,aaRawD,aaRawDet,normTapeRawClock_read g,
    normTapeSeed_read g,normTapeLeg_read g]
  ring

theorem exceptionTapeRawProj_read (z u v : A) :
    g.f (exceptionTapeRawProj z u v)=aaRawProjection (g.f z) (g.f u) (g.f v) := by
  simp [exceptionTapeRawProj,aaRawProjection,exceptionTapeRawD_read g]

theorem exceptionTapeBankSeed_read (rear : Bool) (z s : A) (k : Fin 3) :
    g.f (exceptionTapeBankSeed rear z s k)=aaPolyBank rear (g.f z) (g.f s) 2 k := by
  simp [exceptionTapeBankSeed,aaPolyBank,Fin.sum_univ_three,normTapeDen_read g,
    normTapeClock_read g,normTapeHead_read g,normTapeNum_read g,normTapeExcept,normTapeOthers_eq,
    aaPolyExcept,pow_two]

theorem exceptionTapeAffine_read (z u v : A) (c k : Fin 3) :
    (g.f (exceptionTapeAffine z u v c k).1,g.f (exceptionTapeAffine z u v c k).2)=
      aaPolyAffine (g.f z) (g.f u) (g.f v) c k := by
  fin_cases c
  · exact normTapeAffine_read g z u v 0 k
  · exact normTapeAffine_read g z u v 1 k
  · simp [exceptionTapeAffine,aaPolyAffine,exceptionTapeBankSeed_read g,normTapeBankDen_read g]

theorem exceptionTapeRow_read (z u v : A) (j k : Fin 3) :
    g.f (exceptionTapeRow z u v j k)=aaPolyMinorCoeffs
      (g.f z) (g.f u) (g.f v) (exceptionFixedKeys j) k := by
  unfold exceptionTapeRow aaPolyMinorCoeffs
  rw [g.sub,normTapeAffProd_read,normTapeAffProd_read]
  simp only [normTapePair_eq,exceptionTapeAffine_read,subR,sub_eq_add_neg]

end Program

section RingRank
variable {R T : Type*} [CommRing R] [CommRing T]

/-- A single fixed clear-pencil determinant, used in both specializations
and both literal orientations. The tap guard is not encoded here. -/
def exceptionRank (z u v : R) : R :=
  pencilMinor (aaPolyMinorCoeffs z u v) exceptionFixedKeys

theorem exceptionRank_map (f : R→+*T) (z u v : R) :
    f (exceptionRank z u v)=exceptionRank (f z) (f u) (f v) := by
  simp only [exceptionRank,pencilMinor,map_add,map_sub,map_mul,aaPolyMinorCoeffs_map]

theorem aaRawProjection_swap (z u v : R) :
    aaRawProjection z u v=aaRawProjection z v u := by
  unfold aaRawProjection
  ring

end RingRank

section RankRead
variable {A R : Type*} [Arithmetic A] [CommRing R]
local instance : Arithmetic R := ringArith R
variable (g : ProgramMap A R)

theorem exceptionTapeRank_read (z u v : A) :
    g.f (exceptionTapeRank z u v)=exceptionRank (g.f z) (g.f u) (g.f v) := by
  simp only [exceptionTapeRank,exceptionTapeDet3,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,
    exceptionTapeRow_read,exceptionRank,pencilMinor,subR,sub_eq_add_neg]

end RankRead

variable {K : Type*} [Field K] [CharZero K]

theorem aaVisible_minor_scale {z u v : K} (p : AAVisiblePencilContact z u v)
    (key : Fin 3×Fin 3) (k : Fin 3) :
    aaPolyMinorCoeffs z u v key k=
      (aaPolyBankDen false z u*aaPolyBankDen true z v)^2 * aaMinorCoeffs z u v key k := by
  let D := aaPolyBankDen false z u*aaPolyBankDen true z v
  have Hu : arithmeticH u 1≠0 := by rw [arithmeticH_one]; exact div_ne_zero p.dU (by norm_num)
  have Hv : arithmeticH v 1≠0 := by rw [arithmeticH_one]; exact div_ne_zero p.dV (by norm_num)
  have e (c j : Fin 3) : aaPolyAffine z u v c j =
      (D*(aaAffine z u v c j).1,D*(aaAffine z u v c j).2) := by
    unfold aaPolyAffine aaAffine
    simp only [aaPolyBank_eq false z u p.u0 Hu p.seedU,aaPolyBank_eq true z v p.v0 Hv p.seedV]
    split <;> apply Prod.ext <;> dsimp only [D] <;> ring
  unfold aaPolyMinorCoeffs aaMinorCoeffs
  simp only [e,aaPolyAffineProduct]
  fin_cases k <;> simp [aaAffineProduct] <;> ring

theorem aaVisible_exceptionRank_zero {z u v : K} (p : AAVisiblePencilContact z u v) :
    exceptionRank z u v=0 := by
  obtain ⟨σ,_,h⟩ := p.rows
  apply pencilMinor_eq_zero _ _ σ
  intro i
  have r := h i
  unfold aaQuadraticValue at r
  simp only [aaVisible_minor_scale p]
  linear_combination (aaPolyBankDen false z u*aaPolyBankDen true z v)^2*r

def excGap (two : Bool) : K := if two then 2 else 1
def excU (two rear : Bool) (v : K) : K := if rear then v else excGap two
def excV (two rear : Bool) (v : K) : K := if rear then excGap two else v

/-- Fixed gap u=1 or 2 in the arithmetic projection, but the determinant
belongs to the original literal orientation, not to reversed order. -/
structure AAOneExceptionPoint (two rear : Bool) (z v : K) : Prop where
  z0 : z≠0
  v0 : v≠0
  v1 : v≠1
  v2 : v≠2
  kappa : arithmeticKappa v≠0
  normalizer : arithmeticD v≠0
  q : causalQ z (arithmeticCoeffs (excGap two : K)) (arithmeticCoeffs v)=0
  d : aaRawProjection z (excGap two : K) v=0
  rank : exceptionRank z (excU two rear v) (excV two rear v)=0

theorem oneExceptionPoint_of_visible {two rear : Bool} {z v : K}
    (p : AAVisiblePencilContact z (excU two rear v) (excV two rear v))
    (v1 : v≠1) (v2 : v≠2) : AAOneExceptionPoint two rear z v := by
  cases rear
  · exact ⟨p.z0,p.v0,v1,v2,p.kappaV,p.dV,p.q,p.rawD,aaVisible_exceptionRank_zero p⟩
  · have dz : aaRawProjection z (excGap two : K) v=0 :=
      (aaRawProjection_swap _ _ _).trans p.rawD
    have qz : causalQ z (arithmeticCoeffs (excGap two : K)) (arithmeticCoeffs v)=0 :=
      (causal_reflection z (arithmeticCoeffs v) (arithmeticCoeffs (excGap two : K))).Q.trans p.q
    exact ⟨p.z0,p.u0,v1,v2,p.kappaU,p.dU,qz,dz,aaVisible_exceptionRank_zero p⟩

#print axioms exceptionTapeRank_read
#print axioms oneExceptionPoint_of_visible

end
end RKResearch.Certified.MixedResidue.AAFour
end
