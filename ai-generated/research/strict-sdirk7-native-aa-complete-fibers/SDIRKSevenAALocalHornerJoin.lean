module
public import SDIRKSevenAALocalHornerSound
public import SDIRKSevenAACubicResidueSound
public import SDIRKSevenAAFastCubicProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.Certified.CoefficientResultant
open RKResearch.FiniteFreeResidueLift
open scoped BigOperators

noncomputable section

/-- Mathematically paid F root at the already-selected Z; no approximate
root coordinate or pivot test enters the normalized F model. -/
theorem wholeZFZero_of_read (a : Spectral101Entry) (r : WholeZRows)
    (z0 : res101ReadVal a (res101F a)=0) :
    (aaFactorZPoly a (wholeZActualInv a r)).eval (aaFactorActualZ a)=0 := by
  rw [res101F_read] at z0
  simp_rw [←res101EvalInt] at z0
  change evalCoeffs (aaFactorF a) (aaFactorActualZ a)=0 at z0
  change (finiteMonic (aaFactorF a) (wholeZActualInv a r)).eval (aaFactorActualZ a)=0
  rw [←eval₂_id,finiteMonic,finitePolynomial_eval₂]
  simp only [RingHom.id_apply]
  simp_rw [mul_assoc,←Finset.mul_sum]
  change wholeZActualInv a r*evalCoeffs (aaFactorF a) (aaFactorActualZ a)=0
  rw [z0,mul_zero]

/-- Read F zeros already paid by an earlier block of the normalized
coefficient identification, without re-running the arithmetic. -/
theorem res101Run_paid_front (pre tail : List Spectral101Entry)
    (paid : res101Run pre tail=true) :
    ∀ a∈tail,res101ReadVal a (res101F a)=0 := by
  induction tail generalizing pre with
  | nil => simp
  | cons b tail ih =>
    simp only [res101Run,res101OnePass,Bool.and_eq_true] at paid
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hh
    · apply res101Zeros_sound
      exact paid.1.1.1
    · exact ih (pre++[b]) paid.2 a hh

/-- The original local-component interface from the literal executable
checks. The stored Q inverse is first paid on all of F; the cubic checker
then specializes precisely that inverse by its exact uniqueness law. -/
def aaComponentZW_of_portable (a : Spectral101Entry) (r : WholeZRows) (w : CubicResidueWitness)
    (fz : res101ReadVal a (res101F a)=0) (wr : wholeZPassed a r=true)
    (cr : cubicWitnessSharedPassed a w=true) : AAComponentZWReceipts a := Classical.choice (by
  let fInv := wholeZActualInv a r
  have f0 : (aaFactorZPoly a fInv).eval (aaFactorActualZ a)=0 := wholeZFZero_of_read a r fz
  have fr : wholeZHeadPassed a r=true := by
    have w := wr
    simp only [wholeZPassed,Bool.and_eq_true] at w
    exact w.1
  have lead : fInv*aaFactorF a (Fin.last 30)=1 := wholeZActualInv_mul a r fr
  let typed := wholeZTyped_of_passed a r wr
  let i := typed.qI
  have ku := cubicKUnit_for_local f0 i typed.qLead w ((cubicWitnessSharedPassed_eq a w) ▸ cr)
  obtain ⟨j,jr⟩ := isUnit_iff_exists_inv.mp ku
  exact ⟨⟨fInv,lead,f0,i,typed.qLead,typed.hV,typed.hBezout,j,jr⟩⟩)

#print axioms wholeZFZero_of_read
#print axioms res101Run_paid_front
#print axioms aaComponentZW_of_portable

end
end RKResearch.Certified.MixedResidue.AAFour
end
