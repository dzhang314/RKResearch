module

public import RKCert.ReviewedNative.BivariateResiduePacked
public import RKCert.ReviewedNative.SDIRK8NegativeFibrePrelude

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open IntegerPolyRootReplay BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

/-- The precise three coefficient relations used in one residue fibre. -/
def negativeModuli (i : Fin 8) : Moduli :=
  ⟨1213,(negativeFibreData i).modulus,(negativeFibreData i).innerDegree,
    (negativeFibreData i).carrierMonic,6⟩

/-- A finite proof can use ordinary reductions, exact packed checkpoint
identities, or both. Only this equality at a pair of residue roots
is needed by the characteristic-zero resultant transfer. -/
def NegativeFibrePayment (i : Fin 8) : Prop :=
  ∀ {R : Type} [CommRing R] [Nontrivial R] (z t : R)
    (_ : RootCondition (negativeModuli i) z t),
    evaluate z t (negativeFibreData i).inverse*Kronecker.value z t negativeTraceC=1

theorem mono_opening_root {R : Type*} [CommRing R]
    (i : Fin 8) (z t : R) (ch : ((1213:ℤ):R)=0)
    (root : IntegerPolyRootReplay.eval (negativeFibreData i).modulus z=0)
    (body : (negativeFibreData i).carrierCheck 1213 carrierData=true)
    (c : carrier z t=0) : evaluate z t (negativeFibreData i).carrierMonic=0 := by
  let d := negativeFibreData i
  have eq : clean 1213 d.modulus d.innerDegree d.carrierMonic=
      clean 1213 d.modulus d.innerDegree (BivariateResidue.scale d.leadingInverse carrierData) :=
    beq_iff_eq.mp body
  have out := congrArg (evaluate z t) eq
  rw [evaluate_clean 1213 ch root,evaluate_clean 1213 ch root,evaluate_scale,
    eval_tensor_eq z t carrierData,show tensorRead z t carrierData=0 from c,mul_zero] at out
  exact out

theorem payment_of_inverse_check (i : Fin 8)
    (inv : (negativeFibreData i).inverseCheck 1213 6 negativeTraceC=true) :
    NegativeFibrePayment i := by
  intro R _ _ z t h
  have computed : (negativeModuli i).reduced
      (.mul (tensorCircuit (negativeFibreData i).inverse) negativeTraceC)=[[1]] :=
    beq_iff_eq.mp inv
  have eq := read_reduced h computed
  simpa only [Kronecker.value,tensorCircuit_read,←eval_tensor_eq z t (negativeFibreData i).inverse,
    evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero] using eq

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
