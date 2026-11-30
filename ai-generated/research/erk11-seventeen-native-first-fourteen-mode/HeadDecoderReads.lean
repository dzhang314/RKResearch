module

public import HeadDecoderLiteral
public import HighLeakReal

@[expose] public section

namespace ERKPhysical.HeadBasis
open ClockMesh Cards ERKEndpoint ERK11HeadNumerators ERKPhysical.PrefixRank
set_option maxRecDepth 120000
set_option maxHeartbeats 0

noncomputable def fLow (t : Tree) (i : Nat) : ℝ :=
  ERKEndpoint.Reviewed.norm A (ERKEndpoint.Reviewed.toRK t) (pIndex i)
noncomputable def lNum (k : Nat) : ℝ := valP W (Ldata[k]!)
noncomputable def eNumerator (t : Tree) : ℝ := valP W (Eerror (.graft .leaf t))
noncomputable def localAmplitude (t : Tree) : ℝ :=
  if t.order=5 then eNumerator t/denA^5 else 0
noncomputable def lowAmplitude (t : Tree) : ℝ := h^(t.order-1)*localAmplitude t

theorem lowAmplitude_small (t : Tree) (ht : t.order < 5) : lowAmplitude t=0 := by
  simp [lowAmplitude,localAmplitude,show t.order≠5 by omega]

noncomputable def tableRead (k : Nat) (t : Tree) : ℝ :=
  ERK11HeadNumerators.rsum 7
    (fun i=>valP W (decTap k i)*valP W (profileNum t i))

private theorem checkedScalar (k : Nat) (hk : k < 6) (t : Tree) (ht:t.order ≤ 5) :
    (240:ℝ)*(t.order:ℝ)*denA*tableRead k t =
      (if k=t.order then (240:ℝ)*denB*denA^t.order else 0) +
        (if t.order=5 then (t.order:ℝ)*denB*lNum k*eNumerator t else 0) := by
  have q := decoderCleared W k hk t ht
  dsimp only at q
  by_cases f:t.order=5
  · by_cases eq:k=5 <;>
      simp only [f,eq,ite_true,ite_false,val_scale,val_mul,val_power,val_sum,val_add,valP,
        Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] at q ⊢ <;>
      simp only [tableRead,denA,denB,lNum,eNumerator] <;>
      nlinarith only [q]
  · by_cases eq:k=t.order <;>
      simp only [eq,f,ite_true,ite_false,val_scale,val_mul,val_power,val_sum,val_add,valP,
        Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] at q ⊢ <;>
      simp only [tableRead,denA,denB,lNum,eNumerator] <;>
      nlinarith only [q]

private theorem quotientRead (k : Nat) (hk : k < 6) (t : Tree) (ht:t.order ≤ 5) :
    (t.order:ℝ)*(tableRead k t/(denB*denA^(t.order-1))) =
      (if k=t.order then (1:ℝ) else 0)+(lNum k/48)*localAmplitude t := by
  have t0 := t.order_pos
  have hPow : denA^t.order=denA*denA^(t.order-1) := by
    calc
      _=denA^(t.order-1+1) := by congr 1;omega
      _=_ := pow_succ' _ _
  have non : (240:ℝ)*denB*denA^t.order≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) denB_NZ) (pow_ne_zero _ denA_NZ)
  apply (mul_right_cancel₀ non)
  calc
    _=(240:ℝ)*(t.order:ℝ)*denA*tableRead k t := by
      rw [hPow]
      field_simp [denB_NZ,denA_NZ] <;> ring
    _=_ := by
      rw [checkedScalar k hk t ht]
      by_cases h5 : t.order=5
      · rw [localAmplitude,if_pos h5,if_pos h5,h5]
        by_cases e:k=5 <;> simp only [e,ite_true,ite_false] <;>
          field_simp [denA_NZ] <;> ring
      · by_cases eq:k=t.order <;>
          simp [localAmplitude,h5,eq] <;> ring

noncomputable def bK (i k : Nat) : ℝ := v ((mixBIds[i]!)[k]!)
noncomputable def coefRead (k : Nat) (t : Tree) : ℝ :=
  ERK11HeadNumerators.rsum 7 (fun i=>bK i k*fLow t i)

private theorem realReadScaled (k : Nat) (hk : k < 6) (t : Tree) :
    coefRead k t=h^(t.order-1)/(denB*denA^(t.order-1))*tableRead k t := by
  rw [coefRead,tableRead,←ERK11HeadNumerators.rsum_left]
  apply ERK11HeadNumerators.rsum_congr
  intro i hi
  have p : bK i k=valP W (decTap k i)/denB := by
    apply (eq_div_iff denB_NZ).2
    rw [mul_comm]
    exact (actualDecoderCoefficient i k hi hk).symm
  rw [p,fLow,literalLowProfile t i hi,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem realDecoderCoefficient (k : Nat) (hk : k < 6) (t : Tree) (ht:t.order ≤ 5) :
    (t.order:ℝ)*coefRead k t =
      h^(t.order-1)*(if k=t.order then 1 else 0)+(lNum k/48)*lowAmplitude t := by
  rw [realReadScaled k hk t]
  have s :
      (t.order:ℝ)*(h^(t.order-1)/(denB*denA^(t.order-1))*tableRead k t)=
        h^(t.order-1)*((t.order:ℝ)*(tableRead k t/(denB*denA^(t.order-1)))) := by ring
  rw [s,quotientRead k hk t ht,lowAmplitude]
  ring

private theorem bPowerForm (i : Nat) (hi : i < 7) (x : ℝ) :
    BReal i x=ERK11HeadNumerators.rsum 6 (fun k=>bK i k*x^k) := by
  apply (mul_left_cancel₀ denB_NZ)
  rw [actualBPolynomial i x hi,←ERK11HeadNumerators.rsum_left]
  apply ERK11HeadNumerators.rsum_congr
  intro k hk
  rw [actualDecoderCoefficient i k hi hk,bK]
  ring

private theorem dPowerForm (i : Nat) (hi : i < 7) (x : ℝ) :
    DReal i x=ERK11HeadNumerators.rsum 5 (fun k=>((k+1:ℕ):ℝ)*bK i (k+1)*x^k) := by
  apply (mul_left_cancel₀ denB_NZ)
  rw [actualDPolynomial i x hi,←ERK11HeadNumerators.rsum_left]
  apply ERK11HeadNumerators.rsum_congr
  intro k hk
  rw [actualDecoderCoefficient i (k+1) hi (by omega),bK]
  ring

private theorem sourceBForm (x : ℝ) :
    Lread x=ERK11HeadNumerators.rsum 6 (fun k=>(lNum k/48)*x^k) := by
  norm_num [Lread,Lstar,ev,arReal,ERK11HeadNumerators.rsum,lNum,valP,Ldata,W] <;> ring

private theorem sourceDForm (x : ℝ) :
    Lprime x=ERK11HeadNumerators.rsum 5 (fun k=>((k+1:ℕ):ℝ)*(lNum (k+1)/48)*x^k) := by
  norm_num [Lprime,Lstar,derivRef,ev,arReal,ERK11HeadNumerators.rsum,lNum,valP,Ldata,W] <;> ring

theorem actualDecoderRead (t : Tree) (ht:t.order ≤ 5) (x : ℝ) :
    (t.order:ℝ)*ERK11HeadNumerators.rsum 7 (fun i=>BReal i x*fLow t i) =
      h^(t.order-1)*x^t.order+Lread x*lowAmplitude t := by
  have b :
      ERK11HeadNumerators.rsum 7 (fun i=>BReal i x*fLow t i)=
        ERK11HeadNumerators.rsum 7 (fun i=>
          (ERK11HeadNumerators.rsum 6 (fun k=>bK i k*x^k))*fLow t i) := by
    apply ERK11HeadNumerators.rsum_congr
    intro i hi
    rw [bPowerForm i hi]
  have tr :
      (t.order:ℝ)*ERK11HeadNumerators.rsum 7 (fun i=>
        (ERK11HeadNumerators.rsum 6 (fun k=>bK i k*x^k))*fLow t i)=
      ERK11HeadNumerators.rsum 6 (fun k=>((t.order:ℝ)*coefRead k t)*x^k) := by
    simp only [coefRead,ERK11HeadNumerators.rsum]
    ring
  rw [b,tr,sourceBForm]
  have c := t.order_pos
  have nn : t.order=1∨t.order=2∨t.order=3∨t.order=4∨t.order=5 := by omega
  simp only [ERK11HeadNumerators.rsum,
    realDecoderCoefficient 0 (by decide) t ht,realDecoderCoefficient 1 (by decide) t ht,
    realDecoderCoefficient 2 (by decide) t ht,realDecoderCoefficient 3 (by decide) t ht,
    realDecoderCoefficient 4 (by decide) t ht,realDecoderCoefficient 5 (by decide) t ht]
  rcases nn with e|e|e|e|e <;> norm_num [e] <;> ring

theorem actualDecoderDerivative (t : Tree) (ht:t.order ≤ 5) (x : ℝ) :
    (t.order:ℝ)*ERK11HeadNumerators.rsum 7 (fun i=>DReal i x*fLow t i) =
      (t.order:ℝ)*h^(t.order-1)*x^(t.order-1)+Lprime x*lowAmplitude t := by
  have b :
      ERK11HeadNumerators.rsum 7 (fun i=>DReal i x*fLow t i)=
        ERK11HeadNumerators.rsum 7 (fun i=>
          (ERK11HeadNumerators.rsum 5 (fun k=>((k+1:ℕ):ℝ)*bK i (k+1)*x^k))*fLow t i) := by
    apply ERK11HeadNumerators.rsum_congr
    intro i hi
    rw [dPowerForm i hi]
  have tr :
      (t.order:ℝ)*ERK11HeadNumerators.rsum 7 (fun i=>
        (ERK11HeadNumerators.rsum 5 (fun k=>((k+1:ℕ):ℝ)*bK i (k+1)*x^k))*fLow t i)=
      ERK11HeadNumerators.rsum 5 (fun k=>((k+1:ℕ):ℝ)*((t.order:ℝ)*coefRead (k+1) t)*x^k) := by
    simp only [coefRead,ERK11HeadNumerators.rsum]
    ring
  rw [b,tr,sourceDForm]
  have c := t.order_pos
  have nn : t.order=1∨t.order=2∨t.order=3∨t.order=4∨t.order=5 := by omega
  simp only [ERK11HeadNumerators.rsum,
    realDecoderCoefficient 1 (by decide) t ht,realDecoderCoefficient 2 (by decide) t ht,
    realDecoderCoefficient 3 (by decide) t ht,realDecoderCoefficient 4 (by decide) t ht,
    realDecoderCoefficient 5 (by decide) t ht]
  rcases nn with e|e|e|e|e <;> norm_num [e] <;> ring

#print axioms actualDecoderRead
#print axioms actualDecoderDerivative
end ERKPhysical.HeadBasis
