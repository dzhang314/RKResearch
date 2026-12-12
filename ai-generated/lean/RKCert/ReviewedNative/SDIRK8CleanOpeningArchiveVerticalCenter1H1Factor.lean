module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ComplementData

@[expose] public section

/-! One exact coefficientwise read of the integral H₁ complement in
the oriented characteristic-1031 ring. This does not use the tensor's
packed imaginary check, any minor, or a nonzero diagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Record
open VerticalCenter1Model (actualH1)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine

/-- The center-one monic degree-33 modulus from the pinned vertical record. -/
def monicComplement : ZP :=
  [466,514,753,503,803,783,180,528,664,127,933,526,724,708,683,944,853,620,587,270,929,590,690,695,632,479,393,121,632,945,409,191,119,1]

private def orientedH1 : ZP :=
  IntegerPolyRootReplay.add actualH1.1 (IntegerPolyRootReplay.scale 558 actualH1.2)

private def scaledH1 : ZP := IntegerPolyRootReplay.scale 665 (shift monicComplement 3)
private def h1Difference : ZP := IntegerPolyRootReplay.sub orientedH1 scaledH1
private def h1Carry : ZP := h1Difference.map (fun a=>a/1031)

private theorem h1_normalization :
    zeroed (IntegerPolyRootReplay.sub h1Difference (IntegerPolyRootReplay.scale 1031 h1Carry))=true := by
  decide

/-- The factor g³ is made explicit. No cancellation is needed for the
coefficient read, and no assertion about H₁ at an actual root is made. -/
theorem actual_h1_read_of_sqrt {R : Type*} [CommRing R] (f : Base→+*R) (g : R)
    (squareRoot : f (Zsqrtd.sqrtd:Base)=(558:R)) (primeZero : ((1031:ℤ):R)=0) :
    semRead f g actualH1=(665:R)*g^3*eval monicComplement g := by
  have eq:=eval_zeroed h1_normalization g
  simp only [h1Difference,eval_sub,eval_scale,primeZero,zero_mul,sub_zero] at eq
  calc
    _=eval orientedH1 g := by
      simp only [semRead,squareRoot,orientedH1,eval_add,eval_scale,Int.cast_ofNat]
    _=eval scaledH1 g := sub_eq_zero.mp eq
    _=_ := by simp only [scaledH1,eval_scale,eval_shift,Int.cast_ofNat,mul_assoc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Record
