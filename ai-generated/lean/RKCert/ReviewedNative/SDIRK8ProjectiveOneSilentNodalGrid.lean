module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalCoeffZero
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalCoeffOne
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalCoeffTwo
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows0
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows1
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows2
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows3
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows4
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows5
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows6
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalRows7

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
open Graded.VerticalSexticProjection.One IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

theorem resultForm_receipt : GridCircuit.check resultFormCircuit=true:=by
  change (List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 ++ List.range' 16 4 ++ List.range' 20 4 ++ List.range' 24 4 ++ List.range' 28 4).all (rowCheck resultFormCircuit)=true
  simp only [List.all_append,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,Bool.true_and]

theorem resultForm_read {K : Type*} [Field K] [CharZero K] (g v : K) :
    Bivariate.value g v resultForm=Silent.eliminated dataOne g v (2*g):=by
  have h:=GridCircuit.vanishes g v _ resultForm_receipt
  change atPoint g v (Silent.eliCircuit dataOne h0 h1 h2)-Bivariate.value g v resultForm=0 at h
  rw [Silent.eliCircuit_read dataOne g v (2*g) _ _ _ (h0_read g v) (h1_read g v) (h2_read g v)] at h
  exact (sub_eq_zero.mp h).symm

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
