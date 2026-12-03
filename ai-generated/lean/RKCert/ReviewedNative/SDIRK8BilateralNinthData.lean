module

public import RKCert.ReviewedNative.BivariateClockRestriction

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral.Ninth
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals

def h : ZP:=[77,-3792,80360,-940800,6728400,-30213120,83966400,-135475200,98784000]
def k : ZP:=[-71,3792,-80360,940800,-6728400,30213120,-83966400,135475200,-98784000]
def invPivot : ZP:=[-685847,29975232,-581111412,6379698864,-43330637952,186740229312,-502481806848,788847534720,-561361812480]
def denPivot : ℤ:=864
def invFirst : ZP:=[53266999836230918519315,-2689527192392468842693426,58649448228974750894972380,-717687793618616567164325040,5361870333257455266194911560,-25167366080164737709411462800,72808711531110332813744089920,-122169006321696012768501888000,92906027386690471915183891200]
def denFirst : ℤ:=100950115732479272448
def invSecond : ZP:=[53266999836230918519315,-2689527192392468842693426,58649448228974750894972380,-717687793618616567164325040,5361870333257455266194911560,-25167366080164737709411462800,72808711531110332813744089920,-122169006321696012768501888000,92906027386690471915183891200]
def denSecond : ℤ:=100950115732479272448
def bigRadix : ℕ:=179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem split00 : decodedCheck bigRadix 80 (.minus (.coeff 36 (.atom raw0.c00)) (.times (.times (.atom raw0.c11) (.atom h)) (.atom k))) d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem split10 : decodedCheck bigRadix 80 (.plus (.coeff 6 (.atom raw0.c10)) (.times (.atom raw0.c11) (.atom k))) d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem split01 : decodedCheck bigRadix 80 (.plus (.coeff 6 (.atom raw0.c01)) (.times (.atom raw0.c11) (.atom h))) d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem first3 : decodedCheck bigRadix 80 (fixFirst h raw3).c d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem first4 : decodedCheck bigRadix 80 (fixFirst h raw4).c d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem second3 : decodedCheck bigRadix 80 (fixSecond k raw3).c d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem second4 : decodedCheck bigRadix 80 (fixSecond k raw4).c d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unitPivot : decodedCheck bigRadix 80 (unitExpr (.atom raw0.c11) invPivot denPivot) d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unitFirst : decodedCheck bigRadix 80 (unitExpr (cross (fixFirst h raw3) (fixFirst h raw4)) invFirst denFirst) d9=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unitSecond : decodedCheck bigRadix 80 (unitExpr (cross (fixSecond k raw3) (fixSecond k raw4)) invSecond denSecond) d9=true := by decide

end RKResearch.Certified.Graded.IntegralWord.Bilateral.Ninth
