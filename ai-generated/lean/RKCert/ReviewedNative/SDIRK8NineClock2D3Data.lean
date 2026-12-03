module

public import RKCert.ReviewedNative.SDIRK8NineFiber2D3Carrier
public import RKCert.ReviewedNative.SDIRK8NinePackedClockRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D3
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

def sites (i : Fin 9) : Form:=
  match i.val with
  | 0=>atom 0 [0,1] []
  | 1=>atom 0 [0,3] []
  | 2=>atom 0 [0,5] []
  | 3=>atom 0 [0,7] []
  | 4=>atom 3 [77,-1012,792] [0,-4]
  | 5=>atom 1 [77,-1014,792] [0,-4]
  | 6=>atom 0 [1,-1] [0,-2]
  | 7=>atom 0 [1,-1] [0,-1]
  | _=>atom 0 [1,-1] []

def prefixInv (i : Fin 9) : Form:=
  match i.val with
  | 0=>atom 0 [1] []
  | 1=>atom 0 [9,-36,24] []
  | 2=>atom 1 [63,-312,216] []
  | 3=>atom 1 [137,-720,504] []
  | 4=>atom 2303454 [16071032340,-87108634008,61322389920] [-6846164760,37109900544,-26124694560]
  | 5=>atom 17079 [399431397,-2165093640,1524184920] [-495500391,2685873480,-1890809640]
  | 6=>atom 5265904450575 [717647928473156679,-3889731394251546264,2738267911581273864] [-1097628403183615782,5949266518160354160,-4188125959345911888]
  | 7=>atom 10256182551903826 [29879126663882181072,-162109547389401337536,114141402042674242752] [2537381802692301372,-13754208322727395224,9682802837303835264]
  | _=>atom 394008 [7469373990,-40482500040,28498311792] [-2274192318,12326383836,-8677444896]

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D3
