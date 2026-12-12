module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TensorFactor

@[expose] public section

/-! The exact center-zero cubic/complement identity over the
quadratic opening. The only data are the historical H₀ lists.
Neither a residue minor nor a physical cubic root is certified. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open RegularClock
open RegularClock.KroneckerSource (tensorValue)
open VerticalCenter2Model (rawGate)
open VerticalCenter2Cross (baseOpening mulReal mulImag cleanBase clean_base_opening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

/-- Exactly the historical center-zero complement, in the basis 1,sqrt(2). -/
def actualH0 : QL :=
  ⟨[-78534144,10625679360,-672238835712,26493411115008,-733828031668224,15473965248995328,-272326806384500736,4626519471496101888,-87863135851195564032,1833643575270636650496,-36713748551683924426752,641788339930386366726144,-9448900602343782658080768,115976762469473266913771520,-1183905783863201980101427200,10041317413277440952531681280,-70647387292774288237422182400,411115162457611992424419164160,-1969597579574417177972205158400,7716059359348428210558939955200,-24484220578802538559100996812800,62104012648518811620466910822400,-123621470513869818672709632000000,188087935612991589517331791872000,-210276312021246208443471101952000,162078485632958890361739018240000,-76575795358803294743030661120000,16619332409134911700472954880000],[55531008,-7512155136,474743697408,-18616602083328,505525226397696,-9910631535575040,134601181496598528,-785091150941552640,-21692520199646576640,968620730387466092544,-23778057081250851323904,441828410889151470108672,-6626884351123670172696576,81802355495149576629780480,-836504041673553226228039680,7098612189866622112675921920,-49951655982444631177077719040,290695959017558723600182149120,-1392706560695441900920897536000,5456066946322462491519693619200,-17312947925175517325853877862400,43914160483993209972845445120000,-87413575312765634156829868032000,132998252539329605776982409216000,-148687805413932561895620870144000,114606796102867586453531000832000,-54147264148070223407889776640000,11751642643626623431920844800000]⟩

private theorem check_re :
    equalCheck (2^192) (q0Component Zsqrtd.re 7 SymmetricSource.q0)
      (mulReal centerZeroCubicQ actualH0)=true := by decide

private theorem check_im :
    equalCheck (2^192) (q0Component Zsqrtd.im 7 SymmetricSource.q0)
      (mulImag centerZeroCubicQ actualH0)=true := by decide

theorem center_zero_tensor_factor {R : Type*} [CommRing R] (f : Base→+*R) (g : R) :
    (7:R)*tensorValue g (f baseOpening) 0 SymmetricSource.coefficients=
      centerZeroCubic (f baseOpening) g*semRead f g actualH0 :=
  center_zero_tensor_factor_of_checks f g actualH0 check_re check_im

theorem raw_gate_center_zero_factor {R : Type*} [CommRing R] (f : Base→+*R) (g : R) :
    rawGate g (f baseOpening) 0=(2:R)^46*7^3*g^6*
      (centerZeroCubic (f baseOpening) g*semRead f g actualH0) :=
  raw_gate_center_zero_factor_of_checks f g actualH0 check_re check_im

theorem raw_gate_center_zero_clean_factor {R : Type*} [CommRing R] (g u : R)
    (clean : u^2=1+2*u) :
    rawGate g u 0=(2:R)^46*7^3*g^6*
      (centerZeroCubic u g*semRead (cleanBase u clean) g actualH0) := by
  simpa only [clean_base_opening] using raw_gate_center_zero_factor (cleanBase u clean) g

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
