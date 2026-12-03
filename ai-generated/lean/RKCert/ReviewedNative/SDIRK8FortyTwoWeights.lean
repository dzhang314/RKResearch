module

public import RKCert.ReviewedNative.SDIRK8FortyTwoCardinalData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing SmallProjectiveCubicCut FirstFeedCircuit PackedCuts
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

private def src (i : Fin 5) := FiveSiteCardinal.Circuit.prodE eData vData i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window0 : decodedCheck 11031304526203974597457456414861827591216226218170224705794538792432397774848431640257320003887617175667569787102671861633294128382337464639166223001902133228245297232354359845986844033174623155170927185464197384241152 41 (.minus (src 0) (.coeff scaleX (.atom (wData 0)))) d42=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1 : decodedCheck 5515652263101987298728728207430913795608113109085112352897269396216198887424215820128660001943808587833784893551335930816647064191168732319583111500951066614122648616177179922993422016587311577585463592732098692120576 41 (.minus (src 1) (.coeff scaleX (.atom (wData 1)))) d42=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2 : decodedCheck 5515652263101987298728728207430913795608113109085112352897269396216198887424215820128660001943808587833784893551335930816647064191168732319583111500951066614122648616177179922993422016587311577585463592732098692120576 41 (.minus (src 2) (.coeff scaleX (.atom (wData 2)))) d42=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3 : decodedCheck 11296055834832869987796435368818511453405415647406310098733607723450775321444793999623495683980919987883591461993135986312493187463513563790506212353947784425723184365930864482290528289970814110895029437915338121462939648 41 (.minus (src 3) (.coeff scaleX (.atom (wData 3)))) d42=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4 : decodedCheck 2824013958708217496949108842204627863351353911851577524683401930862693830361198499905873920995229996970897865498283996578123296865878390947626553088486946106430796091482716120572632072492703527723757359478834530365734912 41 (.minus (src 4) (.coeff scaleX (.atom (wData 4)))) d42=true := by decide

theorem checkedWeights {K : Type*} [CommRing K] (g : K) (rt : eval d42 g=0) (i : Fin 5) :
    Packing.read g (FiveSiteCardinal.Circuit.prodE eData vData i)=(scaleX:K)*eval (wData i) g := by
  have cases : ∀ i : Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl
  · exact FiveSiteCardinal.Circuit.checked_read g rt window0
  · exact FiveSiteCardinal.Circuit.checked_read g rt window1
  · exact FiveSiteCardinal.Circuit.checked_read g rt window2
  · exact FiveSiteCardinal.Circuit.checked_read g rt window3
  · exact FiveSiteCardinal.Circuit.checked_read g rt window4

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
