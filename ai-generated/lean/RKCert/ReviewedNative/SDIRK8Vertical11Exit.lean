module

public import RKCert.ReviewedNative.SDIRK8VerticalGateBezout
public import RKCert.ReviewedNative.SDIRK8Vertical11B00
public import RKCert.ReviewedNative.SDIRK8Vertical11B01
public import RKCert.ReviewedNative.SDIRK8Vertical11B10
public import RKCert.ReviewedNative.SDIRK8Vertical11B11
public import RKCert.ReviewedNative.SDIRK8Vertical11T00
public import RKCert.ReviewedNative.SDIRK8Vertical11T01
public import RKCert.ReviewedNative.SDIRK8Vertical11T10
public import RKCert.ReviewedNative.SDIRK8Vertical11T11
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase11
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def bPolys : Two ZP
  | false,false=>[0,0,0,0,0,0,0,0,336,-3360,6720]
  | false,true=>[0,0,0,0,336,-6048,38640,-114240,120960]
  | true,false=>[0,0,0,0,-336,6048,-38640,114240,-120960]
  | true,true=>[-288,8064,-92736,564480,-1780800,2661120,-1451520]

def nPolys : Two ZP
  | false,false=>[0,0,0,0,0,0,0,0,56,-1008,5040,-6720]
  | false,true=>[0,0,0,0,48,-1344,13776,-67200,154560,-120960]
  | true,false=>[0,0,0,0,-48,1344,-13776,67200,-154560,120960]
  | true,true=>[-36,1440,-23520,205632,-1009680,2667840,-3386880,1451520]

def p : ZP := [535793729456471376615203430060,-13603768663775082360267907327764,79654106832769593534754984433626,511089179075143140795871320875620,-6080786894596954698294843293648880,10751973868746701564017694928989760,46774972168007463930525338194413120,-174234021661785846164774782116902400,154160938608283721185446933255398400]
def q : ZP := [-38267915195179952140321613807,1277969833431515925665240229868,-12873911588995309787722147219951,-7629590508242234332446316687170,830237509052157511232223150724450,-4017935806335213611083676336257320,-539467561497427560164004031958400,45487907413827553821662531306101440,-106387128156928388230568257715376000,77080469304141860592723466627699200]
def L : ℤ := 12360016498189435401840987456

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem bezout : equalCheck 182687704666362864775460604089535377456991567872 (combinationExpr p q bPolys nPolys) (.atom (shift [L] 8))=true := by decide

theorem impossible {K : Type*} [Field K] [CharZero K] (g : K) (ng : g≠0)
    (h : adaptedGates g g g) : False := by
  apply coprime_exit g g g ng h bPolys nPolys p q L 8 182687704666362864775460604089535377456991567872 (by decide)
  · intro i j
    cases i <;> cases j
    · exact b00 g
    · exact b01 g
    · exact b10 g
    · exact b11 g
  · intro i j
    cases i <;> cases j
    · exact t00 g
    · exact t01 g
    · exact t10 g
    · exact t11 g
  · exact bezout

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase11
