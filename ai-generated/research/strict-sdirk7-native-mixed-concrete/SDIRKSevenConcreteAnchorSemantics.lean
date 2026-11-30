module

public import SDIRKSevenResidueSound
public import SDIRKSevenConcreteMixedData
public import SDIRKSevenSpectralGateTapes
public import SDIRKSevenMixedMinorGuard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact binding of the finite program to native mixed-anchor reads -/
namespace RKResearch.Certified.MixedResidue

open RKResearch Polynomial
open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.Certified.SDIRKSeven.Anchored
open RKResearch.Certified.CoefficientResultant
open scoped BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

local instance : Arithmetic K := fieldOps K

omit [CharZero K] in
@[simp] theorem numR_field (n : Nat) : (numR n : K)=(n:K) := by
  unfold numR
  rw [Int.ofNat_eq_natCast,Int.cast_natCast]

omit [CharZero K] in
@[simp] theorem subR_field (x y : K) : subR x y=x-y :=
  (sub_eq_add_neg _ _).symm

omit [CharZero K] in
@[simp] theorem divR_field (x y : K) : divR x y=x/y :=
  (div_eq_mul_inv _ _).symm

omit [CharZero K] in
@[simp] theorem powR_field (x : K) (n : Nat) : powR x n=x^n := by
  induction n with
  | zero => simp [powR]
  | succ n ih => simp [powR,ih,pow_succ']

omit [CharZero K] in
theorem denominator_field (z : K) : horner z spacingDen=mixedFiberDen z := by
  norm_num [horner,spacingDen,fieldOps,numR_field,mixedFiberDen,cubicFiberMinor,cubicBezout,
    coeffWedge,mixedProjectionQ,mixedProjectionG,List.foldr]
  ring

omit [CharZero K] in
theorem numerator_field (z : K) : horner z spacingNum=mixedFiberNum z := by
  norm_num [horner,spacingNum,fieldOps,numR_field,mixedFiberNum,cubicFiberNumerator,cubicBezout,
    coeffWedge,mixedProjectionQ,mixedProjectionG,List.foldr]
  ring

omit [CharZero K] in
theorem spacing_field (z : K) : spacing z=mixedFiberNum z/mixedFiberDen z := by
  rw [spacing,divR_field,numerator_field,denominator_field]

set_option maxHeartbeats 7800000 in
set_option maxRecDepth 4096 in
theorem centerT_field (z v : K) :
    bihorner z v centerTCoeffs/720=mixedCenterT z v := by
  norm_num [bihorner,horner,centerTCoeffs,fieldOps,numR_field,mixedCenterT,causalT,zeroCausalCoeffs,
    arithmeticCoeffs,causalAdvance,betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial,
    List.foldr]
  ring

set_option maxHeartbeats 7800000 in
set_option maxRecDepth 4096 in
theorem centerL_field (z v : K) :
    bihorner z v centerLCoeffs/5040=causalL z zeroCausalCoeffs (arithmeticCoeffs v) := by
  norm_num [bihorner,horner,centerLCoeffs,fieldOps,numR_field,causalL,zeroCausalCoeffs,
    arithmeticCoeffs,causalAdvance,betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial,
    List.foldr]
  ring

set_option maxHeartbeats 7800000 in
set_option maxRecDepth 4096 in
theorem centerM_field (z v : K) :
    bihorner z v centerMCoeffs/5040=causalM z zeroCausalCoeffs (arithmeticCoeffs v) := by
  norm_num [bihorner,horner,centerMCoeffs,fieldOps,numR_field,causalM,zeroCausalCoeffs,
    arithmeticCoeffs,causalAdvance,betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial,
    List.foldr]
  ring

omit [CharZero K] in
def polynomialOf (p : List K) : K[X] := p.foldr (fun a t=>C a+X*t) 0

omit [CharZero K] in
@[simp] theorem polynomialOf_nil : polynomialOf ([] : List K)=0 := rfl

omit [CharZero K] in
@[simp] theorem polynomialOf_cons (a : K) (p : List K) :
    polynomialOf (a::p)=C a+X*polynomialOf p := rfl

omit [CharZero K] in
private theorem polynomial_addCoeffs (a b : List K) :
    polynomialOf (addCoeffs a b)=polynomialOf a+polynomialOf b := by
  induction a generalizing b with
  | nil => simp [addCoeffs]
  | cons c a ih =>
    cases b with
    | nil => simp [addCoeffs]
    | cons d b =>
      simp only [addCoeffs,polynomialOf_cons,map_add,ih]
      ring

omit [CharZero K] in
private theorem polynomial_map (a : K) (f : List K) :
    polynomialOf (f.map (a*·))=C a*polynomialOf f := by
  induction f with
  | nil => simp
  | cons b f ih =>
    simp only [List.map_cons,polynomialOf_cons,map_mul,ih]
    ring

omit [CharZero K] in
@[simp] theorem polynomial_nodalCons (x : K) (f : List K) :
    polynomialOf (nodalCons x f)=(X-C x)*polynomialOf f := by
  simp only [nodalCons,polynomial_addCoeffs,polynomialOf_cons,polynomial_map,numR_field,
    Nat.cast_zero,map_zero,zero_add,map_neg]
  ring

omit [CharZero K] in
@[simp] theorem polynomial_nodalCoeffs (xs : List K) :
    polynomialOf (nodalCoeffs xs)=(xs.map (fun x=>X-C x)).prod := by
  induction xs with
  | nil => simp [nodalCoeffs]
  | cons x xs ih =>
    change polynomialOf (nodalCons x (nodalCoeffs xs))=(X-C x)*(xs.map (fun x=>X-C x)).prod
    rw [polynomial_nodalCons,ih]

omit [CharZero K] in
@[simp] theorem polynomial_withP₂ (f : List K) :
    polynomialOf (withP₂ f)=anchorPolynomial*polynomialOf f := by
  norm_num [withP₂,polynomial_addCoeffs,polynomialOf_cons,polynomial_map,numR_field,anchorPolynomial]
  have e : (fun x : K => -(4*x)) = (fun x=> (-4:K)*x) := by funext x; ring
  rw [e]
  rw [polynomial_map,map_neg]
  ring

omit [CharZero K] in
theorem meanFrom_field' (z : K) (n : Nat) (f : List K) :
    meanFrom z n f=uniformMean z ((X:K[X])^n*polynomialOf f) := by
  induction f generalizing n with
  | nil => simp [meanFrom]
  | cons a f ih =>
    rw [polynomialOf_cons,mul_add,map_add]
    have e₁ : (X:K[X])^n*C a=C a*X^n := mul_comm _ _
    have e₂ : (X:K[X])^n*(X*polynomialOf f)=X^(n+1)*polynomialOf f := by
      rw [pow_succ,mul_assoc]
    rw [e₁,e₂,C_mul',map_smul,smul_eq_mul,uniformMean_X_pow,←ih (n+1)]
    simp only [meanFrom,powR_field,divR_field,numR_field]

omit [CharZero K] in
theorem meanFrom_field (z : K) (f : List K) :
    meanFrom z 0 f=uniformMean z (polynomialOf f) := by simpa using meanFrom_field' z 0 f

def trioFin (r : Trio K) : Fin 3→K := ![r.r0,r.r1,r.r2]

omit [CharZero K] in
private theorem fixedRear_fin (z v : K) :
    fixedRear z v=trioFin ⟨z-1-2*v,z-1-v,z-1⟩ := by
  funext i
  fin_cases i <;> norm_num [fixedRear,trioFin]

omit [CharZero K] in
def eraseXs (c : K) (r : Trio K) : Fin 4→List K :=
  ![[r.r0,r.r1,r.r2],[c,r.r1,r.r2],[c,r.r0,r.r2],[c,r.r0,r.r1]]

omit [CharZero K] in
private theorem fullFour (c : K) (r : Trio K) :
    fullNodal (anchorFour c (trioFin r))=
      polynomialOf (nodalCoeffs [c,r.r0,r.r1,r.r2]) := by
  simp only [fullNodal,Lagrange.nodal_eq,Fin.prod_univ_succ,Fin.prod_univ_zero,
    anchorFour,Fin.cons_zero,Fin.cons_succ,polynomial_nodalCoeffs,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil]
  norm_num [trioFin]

omit [CharZero K] in
private theorem erasedFour (c : K) (r : Trio K) (i : Fin 4) :
    erasedNodal (anchorFour c (trioFin r)) i=polynomialOf (nodalCoeffs (eraseXs c r i)) := by
  let f := anchorFour c (trioFin r)
  have h : fullNodal f=(X-C (f i))*erasedNodal f i :=
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)
  change erasedNodal f i=_
  apply mul_left_cancel₀ (X_sub_C_ne_zero (f i))
  rw [←h]
  change fullNodal (anchorFour c (trioFin r))=_
  rw [fullFour]
  fin_cases i <;> norm_num [f,anchorFour,trioFin,eraseXs,polynomial_nodalCoeffs] <;> ring

omit [CharZero K] in
private theorem seedAt_field (v x : K) :
    seedAt (samples v) x=arithmeticH v x := by
  simp [seedAt,samples,arithmeticH]
  ring

omit [CharZero K] in
private theorem primitiveAt_field (v x : K) :
    primitiveAt (samples v) x=arithAdvanceRead v x := by
  norm_num [primitiveAt,samples,arithAdvanceRead,cubicRead,causalAdvance,arithmeticCoeffs,
    powR_field,numR_field,subR_field,divR_field]

omit [CharZero K] in
private theorem kappa_field (v : K) : kappa v=arithmeticKappa v := by
  norm_num [kappa,arithmeticKappa,powR_field,numR_field,subR_field]

omit [CharZero K] in
private theorem vcard_field (z a c : K) (r : Trio K) (i : Fin 4) :
    meanFrom z 0 (nodalCons 1 (nodalCoeffs (a::eraseXs c r i)))=
      anchorSlope z a c (trioFin r) i := by
  rw [meanFrom_field,polynomial_nodalCons,anchorSlope,erasedFour]
  change uniformMean z ((X-C 1)*polynomialOf (nodalCons a (nodalCoeffs (eraseXs c r i))))=_
  rw [polynomial_nodalCons,mul_assoc]

omit [CharZero K] in
private theorem ucard_field (z a c : K) (r : Trio K) (i : Fin 4) :
    (anchorFour c (trioFin r) i-1)*meanFrom z 0 (withP₂ (nodalCoeffs (a::eraseXs c r i)))=
      anchorOffset z a c (trioFin r) i := by
  rw [meanFrom_field,polynomial_withP₂,anchorOffset,pushedAnchor_apply,shiftedAnchor,erasedFour]
  change _ * uniformMean z (anchorPolynomial*polynomialOf
    (nodalCons a (nodalCoeffs (eraseXs c r i))))=_
  rw [polynomial_nodalCons]
  congr 2
  ring

omit [CharZero K] in
private theorem bcard_field (z a c : K) (r : Trio K) :
    meanFrom z 0 (nodalCoeffs [a,c,r.r0,r.r1,r.r2])=anchorB z a c (trioFin r) := by
  rw [meanFrom_field,anchorB,fixedPolyFive,fullFour]
  exact congrArg (uniformMean z) (polynomial_nodalCons a _)

omit [CharZero K] in
private theorem dcard_field (z a c : K) (r : Trio K) :
    meanFrom z 0 (nodalCons 1 (nodalCoeffs [a,c,r.r0,r.r1,r.r2]))=
      anchorD z a c (trioFin r) := by
  rw [meanFrom_field,anchorD,fixedPolySix,fixedPolyFive,fullFour,polynomial_nodalCons]
  exact congrArg (fun q=>uniformMean z ((X-C 1)*q)) (polynomial_nodalCons a _)

set_option maxHeartbeats 5400000 in
omit [CharZero K] in
theorem anchorCoreOn_field (z v a c : K) (r : Trio K) :
    anchorCoreOn z v a c r=(anchorDeltaAlpha z v a c (trioFin r),anchorDet z v a c (trioFin r)) := by
  have hv0 := vcard_field z a c r (0:Fin 4)
  have hv1 := vcard_field z a c r (1:Fin 4)
  have hv2 := vcard_field z a c r (2:Fin 4)
  have hv3 := vcard_field z a c r (3:Fin 4)
  have hu1 := ucard_field z a c r (1:Fin 4)
  have hu2 := ucard_field z a c r (2:Fin 4)
  have hu3 := ucard_field z a c r (3:Fin 4)
  change meanFrom z 0 (nodalCons 1 (nodalCoeffs [a,r.r0,r.r1,r.r2]))=_ at hv0
  change meanFrom z 0 (nodalCons 1 (nodalCoeffs [a,c,r.r1,r.r2]))=_ at hv1
  change meanFrom z 0 (nodalCons 1 (nodalCoeffs [a,c,r.r0,r.r2]))=_ at hv2
  change meanFrom z 0 (nodalCons 1 (nodalCoeffs [a,c,r.r0,r.r1]))=_ at hv3
  change (r.r0-1)*meanFrom z 0 (withP₂ (nodalCoeffs [a,c,r.r1,r.r2]))=_ at hu1
  change (r.r1-1)*meanFrom z 0 (withP₂ (nodalCoeffs [a,c,r.r0,r.r2]))=_ at hu2
  change (r.r2-1)*meanFrom z 0 (withP₂ (nodalCoeffs [a,c,r.r0,r.r1]))=_ at hu3
  simp only [anchorCoreOn,Trio.map,Trio.zip,subR_field,divR_field,powR_field,numR_field,
    Nat.cast_one,Nat.cast_ofNat,seedAt_field,primitiveAt_field,kappa_field]
  simp only [hv0,hv1,hv2,hv3,hu1,hu2,hu3,bcard_field,dcard_field,lerp3,det3,
    subR_field,divR_field,anchorDeltaAlpha,anchorDet,anchorEta,anchorK,anchorG,anchorE,
    seamAlpha,seamBeta,sampleDet,slopeSamples,frontSlope,anchorPoly,rearEval,
    arithFourthAffine,arithFourthSlope,trioFin]
  norm_num

omit [CharZero K] in
theorem anchorCore_field (z v a c : K) :
    anchorCore z v a c=(anchorDeltaAlpha z v a c (fixedRear z v),anchorDet z v a c (fixedRear z v)) := by
  simp only [anchorCore,subR_field,numR_field,Nat.cast_one,Nat.cast_ofNat,
    fixedRear_fin,anchorCoreOn_field]

theorem gateProgram_field (z : K) :
    gateProgram z=⟨anchorGateValues z (mixedFiberNum z/mixedFiberDen z) 0,
      anchorGateValues z (mixedFiberNum z/mixedFiberDen z) 1,
      anchorGateValues z (mixedFiberNum z/mixedFiberDen z) 2⟩ := by
  simp only [gateProgram,spacing_field,divR_field,numR_field,Nat.cast_ofNat,
    centerT_field,centerL_field,centerM_field,anchorCore_field,anchorGateValues,
    spectralCenterLeft,spectralCenterRight]
  rfl

#print axioms gateProgram_field

end
end RKResearch.Certified.MixedResidue
end
