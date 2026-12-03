module

public import RKCert.ReviewedNative.SDIRK8FortyTwoCards
public import RKCert.ReviewedNative.SDIRK8FortyTwoMoments
public import RKCert.ReviewedNative.SDIRK8FortyTwoLines
public import RKCert.ReviewedNative.SDIRK8FortyTwoWeights
public import RKCert.ReviewedNative.SDIRK8FortyTwoSquareUnit
public import RKCert.ReviewedNative.SDIRK8FortyTwoInputs

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing FiveSiteCardinal
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K]

/-- The scaled division-free square is nonzero in every original d42
fibre, not just at the two linear residue checks. -/
theorem scaled_square_nonzero (g : K) (rt : eval d42 g=0) :
    squareRead (fun i=>eval (clockNum i) g) (fun k=>eval (shiftMoment k) g)
      (eval defect0 g) (eval defect1 g)≠0 := by
  let P : (Fin 5→ZP)→Fin 5→K:=fun v i=>eval (v i) g
  have ce (i : Fin 5) : corner (P clockNum) i (P clockNum i)=(scaleE:K)*P eData i:=
    (Circuit.cardE_read g clockNum i).symm.trans (checkedCards g rt i)
  have cv (i : Fin 5) : readCorner (P clockNum) i (fun k=>eval (shiftMoment k) g)=(scaleV:K)*P vData i:=
    (Circuit.massE_read g clockNum shiftMoment i).symm.trans (checkedMoments g rt i)
  have ci (i : Fin 5) : lineRead (P clockNum) (P vData) (eval defect0 g) (eval defect1 g) i=
      (scaleI:K)*P iData i:=
    (Circuit.lineE_read g clockNum vData defect0 defect1 i).symm.trans (checkedLines g rt i)
  have cw (i : Fin 5) : P eData i*P vData i=(scaleX:K)*P wData i:=
    (Circuit.prodE_read g eData vData i).symm.trans (checkedWeights g rt i)
  have e:=calibrated_square (P clockNum) (fun k=>eval (shiftMoment k) g) (eval defect0 g) (eval defect1 g)
    (P eData) (P vData) (P iData) (P wData) (scaleE:K) (scaleV:K) (scaleI:K) (scaleX:K) ce cv ci cw
  have hE : (scaleE:K)≠0:=by exact_mod_cast (by decide : scaleE≠0)
  have hV : (scaleV:K)≠0:=by exact_mod_cast (by decide : scaleV≠0)
  have hI : (scaleI:K)≠0:=by exact_mod_cast (by decide : scaleI≠0)
  have hX : (scaleX:K)≠0:=by exact_mod_cast (by decide : scaleX≠0)
  exact e.trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hV hI))
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hE hV) hX))) (contract_nonzero g rt))

theorem original_square_nonzero (g : K) (c : Fin 5→K) (rt : eval d42 g=0)
    (coords : ∀ i,(carrierScale:K)*c i=eval (clockNum i) g) :
    squareRead c (FivePrefix.M g) (g^2) (CubicReads.firstQuadratic g (c 1))≠0 := by
  intro zero
  have changed:=square_scale c (FivePrefix.M g) (g^2) (CubicReads.firstQuadratic g (c 1))
    (carrierScale:K) ((carrierScale:K)^2) (momentScale:K)
  have moments : (fun k=> (momentScale:K)*(carrierScale:K)^k*FivePrefix.M g k)=
      (fun k=>eval (shiftMoment k) g):=funext fun k=>(moments_read g k).symm
  obtain ⟨a,h⟩:=defects_read g (c 1) (coords 1)
  change eval defect1 g=(carrierScale:K)^2*CubicReads.firstQuadratic g (c 1) at h
  rw [zero,mul_zero,funext coords,moments,←a,←h] at changed
  exact scaled_square_nonzero g rt changed

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
