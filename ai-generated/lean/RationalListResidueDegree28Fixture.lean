module

public import RKCert.ReviewedNative.RationalListResidue

@[expose] public section

namespace RKResearch.Certified.IntegerPolyRootReplay.RationalResidue.Degree28Fixture

/-- Ascending integer coefficients of 13^27 W_primitive(y/13).
Exported from 73c594814: ai-generated/research/sdirk8-linear-order-witness/verify.py.
This only tests the arithmetic API; it is not a tableau construction. -/
def P : ZP := [
  48090028720274650548783264317182556127186334482432000000000, -24908168721783280540651844595053529071004204013977600000000, 4805451832055678973931936830829667796782734463139840000000,
  -529100792676185229475834088830076160391338611355648000000, 38910136355529754690978255140018705355368380346316800000, -2067869515906072664406677431423984145706114240061440000,
  83215622455511552860720380818284153397297311580160000, -2615496329976866589948388318791086408237488886784000, 65639070049512420857524183856657239707963684864000,
  -1337149511674977940679248406546544539993276928000, 22390006138672743511082250389183435232468787200, -311136770967084386245909882269369725091379200,
  3614219277350904434684094645092582794464000, -35280030535345352042190965070380203142400, 290420923460015256906255846445652558400,
  -2020018772678668467377322778816590720, 11876647697010197646635011246161200, -58960055842325081011187672430560,
  246462761037273985691938920560, -863533539202635457315184480, 2518824646349405333530500,
  -6058608000553487641808, 11860061928580100820, -18551925227837716,
  22591522079191, -20598704932, 13206219,
  -5300, 1
]

def y : QP := [0, 1]
def high : QP := List.replicate 27 0 ++ [1]
def groupedFactors : List QP := [y, [13/2]]

/-- With P(y)=0, y·tail(P)(y)=-P[0]. A single supplied
reciprocal suffices for the grouped product y·(13/2). -/
def groupedReciprocal : QP :=
  (P.drop 1).map fun a => -(2 * (a : ℚ)) / (13 * (P[0]! : ℚ))

theorem explicit_degree : P.length = 29 ∧ P[28]! = 1 := by decide +kernel

theorem mixed_denominators :
    mulQ P 28 [1/2, 2/3] [1/5, -7/11] = [1/10, -61/330, -14/33] := by
  decide +kernel

theorem monic_boundary :
    mulQ P 28 high y = (P.take 28).map (fun a => -(a : ℚ)) := by
  decide +kernel

theorem grouped_checked :
    inverseObs P 28 (prodQ P 28 groupedFactors) groupedReciprocal = true := by
  decide +kernel

theorem y_reciprocal_at_root {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : eval P x = 0) :
    qEval (factorReciprocal P 28 [] [[13/2]] groupedReciprocal) x = x⁻¹ := by
  have h := eval_factorReciprocal hx (degree:=28) (pre:=[]) (post:=[[13/2]]) (p:=y)
    (u:=groupedReciprocal) grouped_checked
  simpa [y, qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner] using h

end RKResearch.Certified.IntegerPolyRootReplay.RationalResidue.Degree28Fixture
