module

public import RKCert.ReviewedNative.SDIRK8VerticalGateBezout
public import RKCert.ReviewedNative.SDIRK8Vertical21B00
public import RKCert.ReviewedNative.SDIRK8Vertical21B01
public import RKCert.ReviewedNative.SDIRK8Vertical21B10
public import RKCert.ReviewedNative.SDIRK8Vertical21B11
public import RKCert.ReviewedNative.SDIRK8Vertical21T00
public import RKCert.ReviewedNative.SDIRK8Vertical21T01
public import RKCert.ReviewedNative.SDIRK8Vertical21T10
public import RKCert.ReviewedNative.SDIRK8Vertical21T11
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase21
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def bPolys : Two ZP
  | false,false=>[0,0,0,0,0,0,0,0,0,6720,-53760,80640]
  | false,true=>[0,0,0,0,336,-8064,68880,-255360,302400]
  | true,false=>[0,0,0,0,0,-8064,120960,-618240,1370880,-967680]
  | true,true=>[-288,10080,-141120,1008000,-3635520,6108480,-3628800]

def nPolys : Two ZP
  | false,false=>[0,0,0,0,0,0,0,0,0,1344,-20160,80640,-80640]
  | false,true=>[0,0,0,0,48,-1680,21840,-132720,356160,-302400]
  | true,false=>[0,0,0,0,0,-1344,32256,-275520,1075200,-1854720,967680]
  | true,true=>[-36,1728,-33600,342720,-1916880,5671680,-7922880,3628800]

def p : ZP := [174375283184645571193703200,-4883355979893474231260664512,47293170175343590778324392760,-113328435029837158480021608760,-745116149543180316982122501760,4609399574249768189207961581440,-8278649538939209926383007276800,4725355700733404076342887270400]
def q : ZP := [-13409825617556979233677063,486187859871007580276267320,-6523749525418646501069525860,33404943992696749195692198640,27386855736357504642031948480,-910351534376233024010264232960,3324764242927493447663285177600,-4729994232061280472734364547200,2362677850366702038171443635200]
def L : ℤ := 766888922497278162377472768

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem bezout : equalCheck 356811923176489970264571492362373784095686656 (combinationExpr p q bPolys nPolys) (.atom (shift [L] 9))=true := by decide

theorem impossible {K : Type*} [Field K] [CharZero K] (g : K) (ng : g≠0)
    (h : adaptedGates g (2*g) g) : False := by
  apply coprime_exit g (2*g) g ng h bPolys nPolys p q L 9 356811923176489970264571492362373784095686656 (by decide)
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

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase21
