module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0H0Data
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FactorChecked

@[expose] public section

/-! Reduce the actual checked integral H₀ coefficient pair, independently
of any minor or root hypothesis. Only the two finite integer lists in
the public factor and the already recorded degree-27 modulus are used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Record
open VerticalCenter0Model
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine

private def orientedH0 : ZP :=
  IntegerPolyRootReplay.add actualH0.1 (IntegerPolyRootReplay.scale 558 actualH0.2)

private def scaledH0 : ZP := IntegerPolyRootReplay.scale 642 monicComplement
private def h0Difference : ZP := IntegerPolyRootReplay.sub orientedH0 scaledH0
private def h0Carry : ZP := h0Difference.map (fun a=>a/1031)

private theorem h0_normalization :
    zeroed (IntegerPolyRootReplay.sub h0Difference (IntegerPolyRootReplay.scale 1031 h0Carry))=true := by
  decide

/-- This read is at any ring map with the given square-root image and
prime killing. No diagonal factor or nonzero diagonal is required. -/
theorem actual_h0_read_of_sqrt {R : Type*} [CommRing R] (f : Base→+*R) (g : R)
    (squareRoot : f (Zsqrtd.sqrtd:Base)=(558:R)) (primeZero : ((1031:ℤ):R)=0) :
    semRead f g actualH0=(642:R)*eval monicComplement g := by
  have eq:=eval_zeroed h0_normalization g
  simp only [h0Difference,eval_sub,eval_scale,primeZero,zero_mul,sub_zero] at eq
  calc
    _=eval orientedH0 g := by
      simp only [semRead,squareRoot,orientedH0,eval_add,eval_scale,Int.cast_ofNat]
    _=eval scaledH0 g := sub_eq_zero.mp eq
    _=_ := by simp only [scaledH0,eval_scale,Int.cast_ofNat]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Record
