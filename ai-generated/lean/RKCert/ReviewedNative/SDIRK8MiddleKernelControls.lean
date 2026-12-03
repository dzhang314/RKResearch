module

public import RKCert.ReviewedNative.SDIRK8MiddleMomentMatrix
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ThreeCoordinateKernel
variable {K : Type*} [Field K]

def delta (g : K) : K := -1+g*(54+g*(-1296+g*(18000+g*(-158760+g*(922320+g*(-3538080+g*(8709120+g*(-12700800+g*(8467200)))))))))
def polar (g : K) : K := 0+g*(1+g*(-126+g*(7419+g*(-271428+g*(6919290+g*(-130626180+g*(1894702680+g*(-21620973600+g*(197149695120+g*(-1450993910400+g*(8670595752000+g*(-42173242272000+g*(166873004323200+g*(-535196304115200+g*(1381470987456000+g*(-2837614622976000+g*(4559609045376000+g*(-5586202008576000+g*(5014702586880000+g*(-3087940423680000+g*(1152216576000000+g*(-192036096000000))))))))))))))))))))))

set_option maxHeartbeats 2000000 in
theorem det_control (g : K) :
    dot (row2 g) (cross (row0 g) (row1 g))=56*delta g := by
  dsimp only [row0,row1,row2,dot,cross,delta]
  ring

set_option maxHeartbeats 2000000 in
theorem polar_control (g : K) :
    curve g (cross (row0 g) (row1 g))=2107392*polar g := by
  dsimp only [row0,row1,curve,cross,polar]
  ring

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
