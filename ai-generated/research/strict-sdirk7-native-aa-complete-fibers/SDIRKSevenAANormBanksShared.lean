module
public import SDIRKSevenAAFastCubicProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (gConst gRoot)

section Exact
variable {A : Type u} [Arithmetic A]

/-- Share repeated sample weight factors across all three cardinal
coefficients and both actual Legendre columns. -/
def normBankShared (rear : Bool) (z s : A) : A×(Fin 2→Fin 3→A) :=
  let x := normTapeClock rear z s
  let h := normTapeHead s
  let d := normTapeDen x
  let h0 := normTapeH0 s
  let sc := h0⇈2
  let wt := fun i=>normTapeExcept d i*normTapeExcept h i
  let w0 := wt 0; let w1 := wt 1; let w2 := wt 2
  let x0 := x 0; let x1 := x 1; let x2 := x 2
  let a0 := w0*(normTapeLeg 0 z x0*sc)
  let a1 := w1*(normTapeLeg 0 z x1*sc)
  let a2 := w2*(normTapeLeg 0 z x2*sc)
  let b0 := w0*(normTapeLeg 1 z x0*sc)
  let b1 := w1*(normTapeLeg 1 z x1*sc)
  let b2 := w2*(normTapeLeg 1 z x2*sc)
  let read := fun p0 p1 p2 k=>
    p0*normTapeNum x 0 k+p1*normTapeNum x 1 k+p2*normTapeNum x 2 k
  (normTapeAll d*h0*normTapeAll h,
    fun j k=>if j=0 then read a0 a1 a2 k else read b0 b1 b2 k)

def normDetBanks (z u v : A) : A :=
  let f := normBankShared false z u
  let r := normBankShared true z v
  let fr := fun j k => (f.1*r.2 j k,-(r.1*f.2 j k))
  let p00 := fr 0 0; let p01 := fr 0 1; let p02 := fr 0 2
  let p10 := fr 1 0; let p11 := fr 1 1; let p12 := fr 1 2
  let P := fun j k=>if (j:Fin 2)=0 then
      if (k:Fin 3)=0 then p00 else if k=1 then p01 else p02
    else if k=0 then p10 else if k=1 then p11 else p12
  let M := normTapeRowUsing P
  M 0 0*(M 1 1*M 2 2 ⊖ M 1 2*M 2 1) ⊖
  M 0 1*(M 1 0*M 2 2 ⊖ M 1 2*M 2 0) +
  M 0 2*(M 1 0*M 2 1 ⊖ M 1 1*M 2 0)

theorem normDetBanks_eq (z u v : A) : normDetBanks z u v=normTapeDet z u v := rfl

def normTapeOfBanks (z s w : A) : A :=
  letI : Arithmetic (A×A) := normQuadOps s w
  let q := normDetBanks (z,numR 0) (numR 0,numR 1) (s,-(numR 1:A))
  q.1⇈2+s*q.1*q.2+w*q.2⇈2

def jointNormTapeBanks (z s w : A) : A :=
  jointNormTape.coeffEvalTape w (List.ofFn (fun i : Fin 4=>bihorner z s (bareCoeffs i))) +
    normTapeOfBanks z s w

theorem jointNormTapeBanks_eq (z s w : A) : jointNormTapeBanks z s w=jointNormTape z s w := by
  simp only [jointNormTapeBanks,jointNormTape,normTapeOfBanks,normTapeOfChosen,normDetBanks_eq]

end Exact

def cubicNormBanks (a : Spectral101Entry) (w : CubicResidueWitness) : CubicV a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (CubicV a) := cubicVOps a w
  jointNormTapeBanks (gConst (res101Z a)) (gConst (res101S a)) (gRoot 1)

def cubicKUnitBanksPassed (a : Spectral101Entry) (w : CubicResidueWitness) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (CubicV a) := cubicVOps a w
  cubicVPad a (cubicNormBanks a w*cubicWInvVec a w)==cubicVPad a (numR 1)

def cubicWitnessBanksPassed (a : Spectral101Entry) (w : CubicResidueWitness) : Bool :=
  cubicQLeadPassed a w && cubicKUnitBanksPassed a w

theorem cubicWitnessBanksPassed_eq (a : Spectral101Entry) (w : CubicResidueWitness) :
    cubicWitnessBanksPassed a w=cubicWitnessPassed a w := by
  simp only [cubicWitnessBanksPassed,cubicWitnessPassed,cubicKUnitBanksPassed,
    cubicKUnitPassed,cubicNormBanks,cubicNormValue,jointNormTapeBanks_eq]

end RKResearch.Certified.MixedResidue.AAFour
end
