module
public import SDIRKSevenAAQuadraticNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open scoped Matrix BigOperators

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The literal physical clock, with no division. -/
def aaPolyClock (rear : Bool) (z s : R) (i : Fin 3) : R :=
  if rear then z-aaRawClock s i else aaRawClock s i

def aaPolyCardDen (x : Fin 3→R) (i : Fin 3) : R :=
  (x i-x (aaOthers i 0))*(x i-x (aaOthers i 1))

def aaPolyCardNum (x : Fin 3→R) (i j : Fin 3) : R :=
  if j=0 then x (aaOthers i 0)*x (aaOthers i 1)
  else if j=1 then -(x (aaOthers i 0)+x (aaOthers i 1)) else 1

def aaPolyProd (x : Fin 3→R) : R := x 0*x 1*x 2

def aaPolyExcept (x : Fin 3→R) (i : Fin 3) : R := x (aaOthers i 0)*x (aaOthers i 1)

def aaPolySeed (s : R) (i : Fin 3) : R := aaDoubleH s (aaRawClock s i)

def aaPolyNormalizer (s : R) : R := aaDoubleH s 1

def aaPolyLegSlot (j : Fin 3) : Fin 2 := if j=0 then 0 else 1

/-- One denominator for all three interpolants of one bank. -/
def aaPolyBankDen (rear : Bool) (z s : R) : R :=
  aaPolyProd (aaPolyCardDen (aaPolyClock rear z s))*aaPolyNormalizer s*aaPolyProd (aaPolySeed s)

def aaPolyBank (rear : Bool) (z s : R) (col deg : Fin 3) : R :=
  let x := aaPolyClock rear z s
  let h := aaPolySeed s
  let d := aaPolyCardDen x
  ∑ i : Fin 3,
    aaPolyExcept d i*aaPolyExcept h i*
    (if col=2 then h i^2 else aaRawLeg (aaPolyLegSlot col) z (x i)*(aaPolyNormalizer s)^2)*
    aaPolyCardNum x i deg

def aaPolyAffine (z u v : R) (col deg : Fin 3) : R×R :=
  let f:=aaPolyBankDen true z v*aaPolyBank false z u col deg
  let r:=aaPolyBankDen false z u*aaPolyBank true z v col deg
  if col=2 then (f,-r) else (r,-f)

def aaPolyAffineProduct (a b : R×R) (j : Fin 3) : R :=
  if j=0 then a.1*b.1 else if j=1 then a.1*b.2+a.2*b.1 else a.2*b.2

/-- Polynomial rows for the integral finite-free ideal test. -/
def aaPolyMinorCoeffs (z u v : R) (key : Fin 3 × Fin 3) (k : Fin 3) : R :=
  let c := aaPair key.1
  let d := aaPair key.2
  aaPolyAffineProduct (aaPolyAffine z u v c.1 d.1) (aaPolyAffine z u v c.2 d.2) k-
    aaPolyAffineProduct (aaPolyAffine z u v c.1 d.2) (aaPolyAffine z u v c.2 d.1) k

private theorem aaPolyClock_map (f : R→+*S) (rear : Bool) (z s : R) (i : Fin 3) :
    f (aaPolyClock rear z s i)=aaPolyClock rear (f z) (f s) i := by
  cases rear <;> simp [aaPolyClock,aaRawClock]

private theorem aaPolySeed_map (f : R→+*S) (s : R) (i : Fin 3) :
    f (aaPolySeed s i)=aaPolySeed (f s) i := by
  simp [aaPolySeed,aaRawClock,aaDoubleH,map_ofNat]

private theorem aaPolyNormalizer_map (f : R→+*S) (s : R) :
    f (aaPolyNormalizer s)=aaPolyNormalizer (f s) := by
  simp [aaPolyNormalizer,aaDoubleH,map_ofNat]

private theorem aaPolyBankDen_map (f : R→+*S) (rear : Bool) (z s : R) :
    f (aaPolyBankDen rear z s)=aaPolyBankDen rear (f z) (f s) := by
  simp only [aaPolyBankDen,aaPolyProd,aaPolyCardDen,map_mul,map_sub,aaPolyClock_map,
    aaPolyNormalizer_map,aaPolySeed_map]

private theorem aaPolyLeg_map (f : R→+*S) (j : Fin 2) (z a : R) :
    f (aaRawLeg j z a)=aaRawLeg j (f z) (f a) := by
  unfold aaRawLeg
  split_ifs <;> simp [map_ofNat]

private theorem aaPolyBank_map (f : R→+*S) (rear : Bool) (z s : R) (col deg : Fin 3) :
    f (aaPolyBank rear z s col deg)=aaPolyBank rear (f z) (f s) col deg := by
  unfold aaPolyBank
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have C : f (aaPolyCardNum (aaPolyClock rear z s) i deg)=
      aaPolyCardNum (aaPolyClock rear (f z) (f s)) i deg := by
    unfold aaPolyCardNum
    split_ifs <;> simp only [map_mul,map_add,map_neg,map_one,aaPolyClock_map]
  have N : f (if col=2 then aaPolySeed s i^2
      else aaRawLeg (aaPolyLegSlot col) z (aaPolyClock rear z s i)*(aaPolyNormalizer s)^2) =
      (if col=2 then aaPolySeed (f s) i^2
      else aaRawLeg (aaPolyLegSlot col) (f z) (aaPolyClock rear (f z) (f s) i)*(aaPolyNormalizer (f s))^2) := by
    split_ifs <;> simp only [map_mul,map_pow,aaPolySeed_map,aaPolyNormalizer_map,aaPolyClock_map,aaPolyLeg_map]
  simp only [map_mul,C,N,aaPolyExcept,aaPolyCardDen,map_sub,aaPolySeed_map,aaPolyClock_map]

theorem aaPolyAffine_map (f : R→+*S) (z u v : R) (col deg : Fin 3) :
    (f (aaPolyAffine z u v col deg).1,f (aaPolyAffine z u v col deg).2)=
      aaPolyAffine (f z) (f u) (f v) col deg := by
  unfold aaPolyAffine
  split_ifs <;> simp only [map_mul,map_neg,aaPolyBankDen_map,aaPolyBank_map]

theorem aaPolyMinorCoeffs_map (f : R→+*S) (z u v : R) (key : Fin 3×Fin 3) (k : Fin 3) :
    f (aaPolyMinorCoeffs z u v key k)=aaPolyMinorCoeffs (f z) (f u) (f v) key k := by
  have a (c d : Fin 3) : f (aaPolyAffine z u v c d).1=(aaPolyAffine (f z) (f u) (f v) c d).1 :=
    congrArg Prod.fst (aaPolyAffine_map f z u v c d)
  have b (c d : Fin 3) : f (aaPolyAffine z u v c d).2=(aaPolyAffine (f z) (f u) (f v) c d).2 :=
    congrArg Prod.snd (aaPolyAffine_map f z u v c d)
  unfold aaPolyMinorCoeffs aaPolyAffineProduct
  split_ifs <;> simp only [map_sub,map_add,map_mul,a,b]

theorem aaPolyExcept_prod (x : Fin 3→R) (i : Fin 3) : x i*aaPolyExcept x i=aaPolyProd x := by
  fin_cases i <;> simp [aaPolyExcept,aaPolyProd,aaOthers] <;> ring

end Ring

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem aaPolyDoubleH_read (s x : K) : aaDoubleH s x=2*arithmeticH s x := by
  unfold aaDoubleH arithmeticH
  ring

omit [CharZero K] in
theorem aaPolyLeg_read (j : Fin 2) (z x : K) : aaRawLeg j z x=legScalar j z x := by
  fin_cases j <;> rfl

theorem aaPolySeed_eq (s : K) (n : arithmeticH s 1≠0) (i : Fin 3) :
    aaBankSeed s i=aaPolySeed s i/aaPolyNormalizer s := by
  unfold aaBankSeed aaPolySeed aaPolyNormalizer
  rw [aaPolyDoubleH_read,aaPolyDoubleH_read]
  change arithmeticH s (aaRawClock s i)/arithmeticH s 1=
    2*arithmeticH s (aaRawClock s i)/(2*arithmeticH s 1)
  field_simp

theorem aaPolyClock_injective (rear : Bool) (z s : K) (sn : s≠0) :
    Function.Injective (aaPolyClock rear z s) := by
  intro i j h
  have q : aaRawClock s i=aaRawClock s j := by
    cases rear <;> simpa [aaPolyClock] using h
  have c : (i.val:K)*s=(j.val:K)*s := add_left_cancel q
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ sn c))

theorem aaPolyBank_eq (rear : Bool) (z s : K) (sn : s≠0) (nn : arithmeticH s 1≠0)
    (seeds : ∀ i, aaBankSeed s i≠0) (col deg : Fin 3) :
    aaPolyBank rear z s col deg=aaPolyBankDen rear z s*aaBankColumns rear z s col deg := by
  let x := aaPolyClock rear z s
  let h := aaPolySeed s
  let H0 := aaPolyNormalizer s
  let d := aaPolyCardDen x
  have n0 : H0≠0 := by
    dsimp only [H0,aaPolyNormalizer]
    rw [aaPolyDoubleH_read]
    exact mul_ne_zero (by norm_num) nn
  have nh (i : Fin 3) : h i≠0 := by
    intro h0
    exact seeds i (by rw [aaPolySeed_eq s nn i,show aaPolySeed s i=0 from h0,zero_div])
  have nd (i : Fin 3) : d i≠0 := aaCardinalDen_ne_zero x (aaPolyClock_injective rear z s sn) i
  have bc : aaBankColumns rear z s col=aaInterpolate x (fun i=>
      if col=2 then h i/H0 else aaRawLeg (aaPolyLegSlot col) z (x i)/(h i/H0)) := by
    have k (i : Fin 3) : aaBankSeed s i=h i/H0 := aaPolySeed_eq s nn i
    fin_cases col
    · change aaInterpolate x (fun i=>legScalar 0 z (x i)/aaBankSeed s i)=
        aaInterpolate x (fun i=>if (0:Fin 3)=2 then h i/H0 else aaRawLeg (aaPolyLegSlot 0) z (x i)/(h i/H0))
      apply congrArg (aaInterpolate x)
      funext i
      simp only [ite_eq_right (by decide : (0:Fin 3)≠2),k,aaPolyLeg_read]
      rfl
    · change aaInterpolate x (fun i=>legScalar 1 z (x i)/aaBankSeed s i)=
        aaInterpolate x (fun i=>if (1:Fin 3)=2 then h i/H0 else aaRawLeg (aaPolyLegSlot 1) z (x i)/(h i/H0))
      apply congrArg (aaInterpolate x)
      funext i
      simp only [ite_eq_right (by decide : (1:Fin 3)≠2),k,aaPolyLeg_read]
      rfl
    · change aaInterpolate x (fun i=>aaBankSeed s i)=
        aaInterpolate x (fun i=>if (2:Fin 3)=2 then h i/H0 else aaRawLeg (aaPolyLegSlot 2) z (x i)/(h i/H0))
      apply congrArg (aaInterpolate x)
      funext i
      exact k i
  rw [bc,aaInterpolate,Finset.sum_apply,Finset.mul_sum]
  unfold aaPolyBank
  apply Finset.sum_congr rfl
  intro i _
  have di := (aaPolyExcept_prod d i).symm
  have hi := (aaPolyExcept_prod h i).symm
  have ci : aaCardinalNum x i deg=aaPolyCardNum x i deg := by fin_cases deg <;> rfl
  simp only [aaPolyBankDen,aaLagrange,Pi.smul_apply,smul_eq_mul]
  change aaPolyExcept d i*aaPolyExcept h i*
      (if col=2 then h i^2 else aaRawLeg (aaPolyLegSlot col) z (x i)*H0^2)*aaPolyCardNum x i deg=
    (aaPolyProd d*H0*aaPolyProd h)*
      ((if col=2 then h i/H0 else aaRawLeg (aaPolyLegSlot col) z (x i)/(h i/H0))*((d i)⁻¹*aaCardinalNum x i deg))
  rw [di,hi,ci]
  split <;> field_simp [nd i, nh i, n0]

theorem aaPolyMinorCoeffs_eq (z u v : K) (p : AAAlgebraicPoint z u v) (key : Fin 3×Fin 3) (k : Fin 3) :
    aaPolyMinorCoeffs z u v key k =
      (aaPolyBankDen false z u*aaPolyBankDen true z v)^2 * aaMinorCoeffs z u v key k := by
  let D := aaPolyBankDen false z u*aaPolyBankDen true z v
  have e (c j : Fin 3) : aaPolyAffine z u v c j=(D*(aaAffine z u v c j).1,D*(aaAffine z u v c j).2) := by
    unfold aaPolyAffine aaAffine
    simp only [aaPolyBank_eq false z u p.u0 p.normalizerF p.seedF,
      aaPolyBank_eq true z v p.v0 p.normalizerR p.seedR]
    split <;> apply Prod.ext <;> dsimp only [D] <;> ring
  unfold aaPolyMinorCoeffs aaMinorCoeffs
  simp only [e,aaPolyAffineProduct]
  fin_cases k <;> simp [aaAffineProduct] <;> ring

theorem aaPolyRows_vanish {z u v σ : K} (p : AAAlgebraicPoint z u v)
    (rows : ∀ j,aaQuadraticValue (aaMinorCoeffs z u v j) σ=0) :
    ∀ j,aaQuadraticValue (aaPolyMinorCoeffs z u v j) σ=0 := by
  intro j
  unfold aaQuadraticValue
  simp only [aaPolyMinorCoeffs_eq z u v p]
  have h := rows j
  unfold aaQuadraticValue at h
  linear_combination (aaPolyBankDen false z u*aaPolyBankDen true z v)^2*h

#print axioms aaPolyMinorCoeffs_map
#print axioms aaPolyRows_vanish

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
