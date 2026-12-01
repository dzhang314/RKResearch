module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightLiveLongClockMaps

def residue0 : Bool :=
  ((0x35c * 0x26f + 0x0 * 0x2540be4db + 0x3f0 : Nat) == 1009 * 0x214)

def residue1 : Bool :=
  ((0x71a68469651 * 0x2cf725a342d + 0x33f * 0x56bc763dee82389a6 + 0x3f0 : Nat) == 1009 * 0x5150ae8513530fff177)

def residue2 : Bool :=
  ((0x428093a04b3 * 0x7e2a4452cf9 + 0x13e * 0x56bc763a4b2fa470c + 0x3f0 : Nat) == 1009 * 0x852750f97d2c8be2123)

def residue3 : Bool :=
  ((0xe56063c15e2a1718390 * 0x16b352da97aef94b0dc + 0x6b1a22f813 * 0xc9f2cb2233bb0629a80ba2408 + 0x3f0 : Nat) == 1009 * 0x52a6e5f9188b843c566f53e97263dd82cc8)

def residue4 : Bool :=
  ((0x64f7613a4ae3045bf3a * 0x7129e1cdfa95526a474 + 0x343dcacbd2f * 0xc9f2ca7100b630466be8fab26 + 0x3f0 : Nat) == 1009 * 0xb5d59388eac25b27eaa31668560b08f9952)

def residue5 : Bool :=
  ((0x1bb1424e28a868355332f0ec818b7ba1ea77ed4b72c973c7022a3 * 0x1b936376cbd5ff67560524ab7e272f6fbc04adf6366ee56eaf24d + 0xbb5c5dcb749a88d10d724914b7c92df166e3dfd53e44 * 0x172ebaf8aa423ad5d7e302cee0382af7d7bd961a62e5c2f859f1b3030a0 + 0x3f0 : Nat) == 1009 * 0xc204509ba0b27b302aa3168c4482b089e663d61801205c86e28fed8ea1da8fc711a2fcf6afd38b2d3a36dcfd7215cd603db1e7)

theorem sixGenuineLiveCalibrationUnits : (residue0 &&
    residue1 &&
    residue2 &&
    residue3 &&
    residue4 &&
    residue5) = true := by decide

end RKCert.Portable.SDIRK8DepthEightLiveLongClockMaps

#print axioms RKCert.Portable.SDIRK8DepthEightLiveLongClockMaps.sixGenuineLiveCalibrationUnits
