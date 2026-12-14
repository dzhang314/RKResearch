module

public import RKCert.ReviewedNative.SDIRK8PrimitiveFData
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.SDIRK8Q4CenteredMomentData
public import RKCert.ReviewedNative.PackedScaledResidueChain

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain
open CenteredF.OtherData (Observation)

/-- These are the normalized Q values. The five d^8 factors are
restored after this whole product; no stage factor is divided out. -/
def observedValue (o : Observation) : Value := ⟨o.localScale,o.residue⟩

def q0 : Value := observedValue CenteredF.OtherData.q0
def q1 : Value := observedValue CenteredF.OtherData.q1
def q2 : Value := observedValue CenteredF.OtherData.q2
def q3 : Value := observedValue CenteredF.OtherData.q3
def q4 : Value := ⟨CenteredF.Q4Data.localScale,CenteredF.Q4Data.residue⟩

def ellValue : Value := ⟨Data.ellContent,Data.ellResidue⟩
def deltaValue : Value := ⟨Data.deltaCommon*Data.deltaObs.localScale,Data.deltaObs.residue⟩

def mulRow (a b : Value) (w : Nat) (o : Observation) : Row :=
  ⟨⟨a.content*b.content*o.localScale,o.residue⟩,.mul w o.localScale o.quotient⟩

def q3DeltaRow : Row := mulRow q3 deltaValue 1600 Data.q3Delta
def leftRow : Row := mulRow q0 q3DeltaRow.out 2048 Data.left
def q1EllRow : Row := mulRow q1 ellValue 1472 Data.q1Ell
def q2Q4Row : Row := mulRow q2 q4 1792 Data.q2Q4
def rightRow : Row := mulRow q1EllRow.out q2Q4Row.out 2368 Data.right

def finalContent : Int := leftRow.out.content*rightRow.out.content*Data.finalLocal

def productOK (a b : Value) (r : Row) : Prop :=
  rowOK P (.mul 0 1) r.witness a b r.out

def productDecide (a b : Value) (r : Row) : Decidable (productOK a b r) :=
  rowDecide P (.mul 0 1) r.witness a b r.out

theorem eval_product_row {K : Type*} [CommRing K] {y : K} (root : eval P y = 0)
    {a b : Value} {r : Row} (paid : productOK a b r) :
    r.out.read y = a.read y*b.read y := row_read root paid

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF
