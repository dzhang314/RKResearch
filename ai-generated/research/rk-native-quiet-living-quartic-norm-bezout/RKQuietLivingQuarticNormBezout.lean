module

public import RKQuietLivingQuarticTapeData
public import Mathlib.Data.Int.Cast.Lemmas

@[expose] public section

/-! # Exact integer Bézout exits for the degree-forty and unit-clock alternatives -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
open RKResearch.Certified.Arithmetic

open IntegerTape

private theorem no_common_of_exact_bezout {R : Type*} [CommRing R] [CharZero R]
    {f g a b : Tape} {c : ℤ} (nc : c≠0)
    (eq : trim (add (mul a f) (mul b g))=trim [c]) {x : R}
    (hf : evaluate x f=0) (hg : evaluate x g=0) : False := by
  have e := congrArg (evaluate x) eq
  have z : (c:R)=0 := by
    simpa only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_constant,hf,hg,mul_zero,add_zero] using e.symm
  exact Int.cast_ne_zero.mpr nc z

theorem norm_bezout_identity :
    trim (add (mul bezoutL norm1) (mul bezoutR norm2))=trim [bezoutUnit] := by decide +kernel

theorem norm_common_evaluation_false {R : Type*} [CommRing R] [CharZero R] {x : R}
    (f : evaluate x norm1=0) (g : evaluate x norm2=0) : False :=
  no_common_of_exact_bezout (by unfold bezoutUnit; decide) norm_bezout_identity f g

theorem unit_clock_tape_f :
    trim (IntegerBivariateTape.specializeYOne gateF)=trim endpointF := by decide

theorem unit_clock_tape_p :
    trim (IntegerBivariateTape.specializeYOne gateP)=trim endpointP := by decide

theorem endpoint_bezout_identity :
    trim (add (mul endpointL endpointF) (mul endpointR endpointP))=trim [endpointUnit] := by decide

theorem unit_clock_common_evaluation_false {R : Type*} [CommRing R] [CharZero R] {x : R}
    (f : IntegerBivariateTape.evaluate x 1 gateF=0)
    (g : IntegerBivariateTape.evaluate x 1 gateP=0) : False := by
  have ef := congrArg (evaluate x) unit_clock_tape_f
  have ep := congrArg (evaluate x) unit_clock_tape_p
  simp only [evaluate_trim,IntegerBivariateTape.evaluate_specializeYOne,f,g] at ef ep
  exact no_common_of_exact_bezout (by unfold endpointUnit; decide) endpoint_bezout_identity ef.symm ep.symm

#print axioms norm_bezout_identity
#print axioms norm_common_evaluation_false
#print axioms unit_clock_tape_f
#print axioms unit_clock_tape_p
#print axioms endpoint_bezout_identity
#print axioms unit_clock_common_evaluation_false

end RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
