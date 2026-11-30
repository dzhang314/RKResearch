module

public import Init

/-! A terminal and earlier proper slots of zero scalar weight contribute
nothing to the two positive-power reads. This result only uses the
remaining self tap, not division by the tested scalar weight. -/

@[expose] public section
namespace RKCert.ReviewedNative.DIRK12SingleThirteenGap

theorem firstLive {R : Type u} [Lean.Grind.CommRing R] (w y g t : R)
    (h1 : 2*(t*w*y) = w*y^2)
    (h2 : 3*(t*w*y^2) = w*y^3 + 3*g) :
    6*g = w*y^3 := by
  calc
    6*g = 2*((w*y^3+3*g)-3*(t*w*y^2)) +
      3*y*(2*(t*w*y)-w*y^2) + w*y^3 := by grind
    _ = w*y^3 := by rw [← h2, h1]; grind

/-- An affine profile vanishing in two coordinates is identically zero
as soon as their difference has an inverse. This is the cofactor step
in the proper-live-weight gcd obstruction. -/
theorem twoZeroAffine {R : Type u} [Lean.Grind.CommRing R] (A B a b d : R)
    (h : (b-a)*d=1) (ha : A+B*a=0) (hb : A+B*b=0) :
    B=0 ∧ A=0 := by
  have e : B = 0 := by
    calc
      B = B*((b-a)*d) := by rw [h]; grind
      _ = ((A+B*b)-(A+B*a))*d := by grind
      _ = 0 := by rw [ha,hb]; grind
  have f : A = 0 := by rw [e] at ha; grind
  exact ⟨e,f⟩

def check67 : List (Fin 67 × Fin 67) :=
  [(2,26),(55,66),(41,13),(34,40),(27,13),(13,66),(66,26)]
def check373 : List (Fin 373 × Fin 373) :=
  [(2,156),(150,237),(54,156),(187,127),(320,156),(224,237),(372,156)]

/-- Each pair is (1-x,w), in increasing x order; G is zero here. -/
theorem fourthResidues67 :
    check67.map (fun p => -(p.2*p.1^3)) = [60,14,18,62,61,53,26] ∧
    check67.all (fun p => p.2*p.1^3 != 0) := by decide

theorem fourthResidues373 :
    check373.map (fun p => -(p.2*p.1^3)) = [244,1,277,124,340,204,156] ∧
    check373.all (fun p => p.2*p.1^3 != 0) := by decide

#print axioms firstLive
#print axioms twoZeroAffine
#print axioms fourthResidues67
#print axioms fourthResidues373
end RKCert.ReviewedNative.DIRK12SingleThirteenGap
