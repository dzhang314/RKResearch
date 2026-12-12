module

public import RKCert.ReviewedNative.SDIRK8ClockTensorQ17Q18SourceRead
public import RKCert.ReviewedNative.SDIRK8ClockTensorQuadraticPowerPairs

@[expose] public section

/-! The ten exact coefficients of each of the two smallest
stock chart bands, with shared algebraic weights. No other band
or full-chart coefficient is evaluated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial RegularClock.KroneckerSource

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticHighBandWeight (a b : K) (late : Bool) (k : Fin 4) : K :=
  (quadraticPairValue a (quadraticHighOpeningPair late)*
    quadraticHighCentrePower b (quadraticHighCentreIndex late k))*
      (Nat.choose (if late then 18 else 17) k.val:K)

private theorem quadratic_high_band_weight_read (a b : K) (ha : a^2=2) (hb : b^2=3)
    (late : Bool) (k : Fin 4) :
    (1+a)^(if late then 18 else 17)*
      (((3+b)/2)^((if late then 18 else 17)-k.val)*
        (Nat.choose (if late then 18 else 17) k.val:K))=
      quadraticHighBandWeight a b late k := by
  unfold quadraticHighBandWeight
  rw [←mul_assoc,quadratic_high_outer_power_read a b ha hb late k]

def quadraticPreviousOrdinate (k : Fin 4) : Fin 4 :=
  ⟨k.val-1,(Nat.sub_le _ _).trans_lt k.isLt⟩

/-- One exact width-four q17 block, with both signed canonical
atoms and the separate ordinate shift from the second. -/
theorem canonical_q17_quadratic_triangle (a b : K) (ha : a^2=2) (hb : b^2=3)
    (n k : Fin 4) (hk : k.val≤n.val) :
    let j : Fin 4:=⟨n.val-k.val,(Nat.sub_le _ _).trans_lt n.isLt⟩
    (((canonicalQ17QuadShift (1+a) ((3+b)/2)).comp (C (X:K[X])*X)).coeff k.val).coeff n.val=
      ((q17OriginalHeads false j:K)+(1+a+(3+b)/2)*(q17OriginalHeads true j:K))*
        quadraticHighBandWeight a b false k+
      (if 0<k.val then (q17OriginalHeads true j:K)*
        quadraticHighBandWeight a b false (quadraticPreviousOrdinate k) else 0) := by
  dsimp only
  rw [comp_C_mul_X_coeff,coeff_mul_X_pow',if_pos hk]
  let j : Fin 4:=⟨n.val-k.val,(Nat.sub_le _ _).trans_lt n.isLt⟩
  change ((canonicalQ17QuadShift (1+a) ((3+b)/2)).coeff k.val).coeff j.val=_
  rw [canonical_q17_shift_low_coeff]
  have h := quadratic_high_band_weight_read a b ha hb false k
  have h' := quadratic_high_band_weight_read a b ha hb false (quadraticPreviousOrdinate k)
  change (1+a)^17*(((3+b)/2)^(17-k.val)*(Nat.choose 17 k.val:K))=
    quadraticHighBandWeight a b false k at h
  change (1+a)^17*(((3+b)/2)^(17-(k.val-1))*(Nat.choose 17 (k.val-1):K))=
    quadraticHighBandWeight a b false (quadraticPreviousOrdinate k) at h'
  rw [h,h']

/-- Same original q18 as the checked constant coefficient,
with separate source readings for all four diagonal heads. -/
theorem canonical_q18_quadratic_triangle (a b : K) (ha : a^2=2) (hb : b^2=3)
    (n k : Fin 4) (hk : k.val≤n.val) :
    let j : Fin 4:=⟨n.val-k.val,(Nat.sub_le _ _).trans_lt n.isLt⟩
    (((canonicalQ18QuadShift (1+a) ((3+b)/2)).comp (C (X:K[X])*X)).coeff k.val).coeff n.val=
      q18OriginalHead K j*quadraticHighBandWeight a b true k := by
  dsimp only
  rw [comp_C_mul_X_coeff,coeff_mul_X_pow',if_pos hk]
  let j : Fin 4:=⟨n.val-k.val,(Nat.sub_le _ _).trans_lt n.isLt⟩
  change ((canonicalQ18QuadShift (1+a) ((3+b)/2)).coeff k.val).coeff j.val=_
  rw [canonical_q18_shift_low_coeff]
  have h := quadratic_high_band_weight_read a b ha hb true k
  change (1+a)^18*(((3+b)/2)^(18-k.val)*(Nat.choose 18 k.val:K))=
    quadraticHighBandWeight a b true k at h
  rw [h]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
