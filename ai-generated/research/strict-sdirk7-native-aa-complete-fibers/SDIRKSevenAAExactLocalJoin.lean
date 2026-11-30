module
public import SDIRKSevenAALocalHornerJoin
public import SDIRKSevenAALocalFastHornerSound
public import SDIRKSevenAACubicWithOpsSound
public import SDIRKSevenAAZWOfLocals

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift
open Polynomial

noncomputable section

def AALiteralCubicUnit (a : Spectral101Entry) : Prop :=
    ∃ qInv : AAFactorE a,
      qInv*aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)=1 ∧
      let q := finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) qInv
      let M := MonicQuotient.Q q
      IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) M (aaFactorActualZ a))
        (algebraMap (AAFactorE a) M (aaFactorS a)) (MonicQuotient.root q))

theorem aaCubicBanks_unit (a : Spectral101Entry) (w : CubicResidueWitness)
    (h : cubicWitnessBanksPassed a w=true) : AALiteralCubicUnit a :=
  cubicKUnit_sound a w ((cubicWitnessBanksPassed_eq a w) ▸ h)

theorem aaCubicFast_unit (a : Spectral101Entry) (iv : List Nat) (w : CubicResidueWitness)
    (h : cubicFastPassed a iv w=true) : AALiteralCubicUnit a :=
  cubicFast_sound a iv w h

/-- A proved whole-F inverse becomes the same Q inverse in a separately
checked specialized cubic, by uniqueness. -/
theorem aa_fiber_unit_of_paid_cubic {a : Spectral101Entry} {fInv : AAFactorE a}
    (fZero : (aaFactorZPoly a fInv).eval (aaFactorActualZ a)=0)
    (qInv : AAFactorZ a fInv) (lf : qInv*aaFactorQ fInv (Fin.last 3)=1)
    (cu : AALiteralCubicUnit a) :
    let q := aaSpecializedCubic fZero qInv
    let M := MonicQuotient.Q q
    IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) M (aaFactorActualZ a))
      (algebraMap (AAFactorE a) M (aaFactorS a)) (MonicQuotient.root q)) := by
  let e := aaFactorZSpecialize fZero
  let d := aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)
  have ec : e qInv*d=1 := by
    have p := congrArg e lf
    rw [map_mul,map_one] at p
    change e qInv*e (aaQColumn (aaFactorZZ fInv) (aaFactorZS fInv) (Fin.last 3))=1 at p
    rw [aaQColumn_map] at p
    change e qInv * aaQColumn ((aaFactorZSpecialize fZero) (aaFactorZZ fInv))
      ((aaFactorZSpecialize fZero) (aaFactorZS fInv)) (Fin.last 3)=1 at p
    rw [aaFactorZSpecialize_root,aaFactorZSpecialize_alg] at p
    exact p
  obtain ⟨i,it,iu⟩ := cu
  rw [inverse_from_same_lead it ec] at iu
  exact iu

/-- Both slow and accelerated portable checkers pay the same original
finite component model; the receipt consumer does not perform modular
arithmetic and is independent of the optional compiler leaves. -/
def aaComponent_of_paid_products (a : Spectral101Entry) (r : WholeZRows)
    (fz : res101ReadVal a (res101F a)=0)
    (lead : wholeZActualInv a r*aaFactorF a (Fin.last 30)=1)
    (typed : WholeZTyped a (aaFactorZPoly a (wholeZActualInv a r)))
    (ku : AALiteralCubicUnit a) : AAComponentZWReceipts a := Classical.choice (by
  let fInv := wholeZActualInv a r
  have f0 : (aaFactorZPoly a fInv).eval (aaFactorActualZ a)=0 := wholeZFZero_of_read a r fz
  have unit := aa_fiber_unit_of_paid_cubic f0 typed.qI typed.qLead ku
  obtain ⟨j,jr⟩ := isUnit_iff_exists_inv.mp unit
  exact ⟨⟨fInv,lead,f0,typed.qI,typed.qLead,typed.hV,typed.hBezout,j,jr⟩⟩)

def aaComponent_of_paid_wholeSlow (a : Spectral101Entry) (r : WholeZRows)
    (fz : res101ReadVal a (res101F a)=0)
    (ok : wholeZPassed a r=true) (ku : AALiteralCubicUnit a) : AAComponentZWReceipts a := by
  have f := ok
  simp only [wholeZPassed,Bool.and_eq_true] at f
  exact aaComponent_of_paid_products a r fz (wholeZActualInv_mul a r f.1)
    (wholeZTyped_of_passed a r ok) ku

def aaComponent_of_paid_wholeFast (a : Spectral101Entry) (r : WholeZRows) (iv : List Nat)
    (fz : res101ReadVal a (res101F a)=0)
    (ok : wholeZFastTest a iv r=true) (ku : AALiteralCubicUnit a) : AAComponentZWReceipts a :=
  let t := wholeZTyped_of_fast_check a r iv ok
  aaComponent_of_paid_products a r fz t.leading t.whole ku

theorem aaAllPaidFZero (s : AAJointSReplays) (a : Spectral101Entry)
    (ha : a∈spectral101Entries) : res101ReadVal a (res101F a)=0 := by
  rw [←group101_join] at ha
  rcases List.mem_append.mp ha with h|h
  · rcases List.mem_append.mp h with g|g
    · exact res101Run_paid_front [] res101Group0 s.modSmall a g
    · exact res101Run_paid_front res101Group0 res101Group1 s.modMedium a g
  · have hh : res101Group2=[res101LargeEntry] := rfl
    rw [hh] at h
    obtain rfl := List.mem_singleton.mp h
    exact (res101Wide_sound s.modWide).1.1

#print axioms aaComponent_of_paid_products
#print axioms aaComponent_of_paid_wholeFast
#print axioms aaAllPaidFZero

end
end RKResearch.Certified.MixedResidue.AAFour
end
