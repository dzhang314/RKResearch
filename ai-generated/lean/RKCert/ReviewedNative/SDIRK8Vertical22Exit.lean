module

public import RKCert.ReviewedNative.SDIRK8VerticalGateBezout
public import RKCert.ReviewedNative.SDIRK8Vertical22B00
public import RKCert.ReviewedNative.SDIRK8Vertical22B01
public import RKCert.ReviewedNative.SDIRK8Vertical22B10
public import RKCert.ReviewedNative.SDIRK8Vertical22B11
public import RKCert.ReviewedNative.SDIRK8Vertical22T00
public import RKCert.ReviewedNative.SDIRK8Vertical22T01
public import RKCert.ReviewedNative.SDIRK8Vertical22T10
public import RKCert.ReviewedNative.SDIRK8Vertical22T11
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase22
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def bPolys : Two ZP
  | false,false=>[0,0,0,0,0,0,0,0,0,0,107520,-645120,645120]
  | false,true=>[0,0,0,0,0,8064,-161280,1102080,-3064320,2419200]
  | true,false=>[0,0,0,0,0,-8064,161280,-1102080,3064320,-2419200]
  | true,true=>[-288,12096,-201600,1693440,-7183680,13910400,-9072000]

def nPolys : Two ZP
  | false,false=>[0,0,0,0,0,0,0,0,0,0,26880,-322560,967680,-645120]
  | false,true=>[0,0,0,0,0,1344,-40320,436800,-2123520,4273920,-2419200]
  | true,false=>[0,0,0,0,0,-1344,40320,-436800,2123520,-4273920,2419200]
  | true,true=>[-36,2016,-45696,540288,-3489360,11820480,-18446400,9072000]

def p : ZP := [23106138851064495750,-731760060742073133240,9087550806153497575200,-52510924492880147246400,142671127137672954858240,-168752865935591855769600,71101991418926241177600]
def q : ZP := [-1925175668182652733,77287006547076986470,-1245688229769509662180,10061874766891915146480,-42442369389069770970080,91837155215627740723840,-93264181895161708032000,35550995709463120588800]
def L : ℤ := 3380482173656022349824

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem bezout : equalCheck 170141183460469231731687303715884105728 (combinationExpr p q bPolys nPolys) (.atom (shift [L] 10))=true := by decide

theorem impossible {K : Type*} [Field K] [CharZero K] (g : K) (ng : g≠0)
    (h : adaptedGates g (2*g) (2*g)) : False := by
  apply coprime_exit g (2*g) (2*g) ng h bPolys nPolys p q L 10 170141183460469231731687303715884105728 (by decide)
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

end RKResearch.Certified.Graded.DepthNine.VerticalNodes.Phase22
