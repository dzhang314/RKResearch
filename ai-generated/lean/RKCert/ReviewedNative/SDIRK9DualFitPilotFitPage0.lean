module

public import RKCert.ReviewedNative.SDIRK9DualFitPilotAtoms00
public import RKCert.ReviewedNative.SDIRK9DualFitPilotAtoms01

@[expose] public section

namespace RKResearch.Certified.SDIRK9DualFitPilot
open RKResearch.Certified.CubicTowerProductGate

def g_m01_1 : Window := ⟨0xca80,164,2,2,[⟨-0x1,a0,a1⟩,⟨-0x1,a1,a2⟩]⟩
def g_m11_1 : Window := ⟨0xca80,165,2,2,[⟨0x1,a1,a2⟩,⟨0x1,a1,a3⟩,⟨-0x1,a2,a4⟩]⟩
def g_m01_3 : Window := ⟨0xca80,165,166,164,[⟨-0x1,a1,a5⟩,⟨-0x1,a2,a6⟩]⟩
def g_m11_3 : Window := ⟨0xca80,166,164,2,[⟨0x1,a1,a2⟩,⟨0x1,a1,a7⟩,⟨-0x1,a2,a8⟩]⟩
def g_m01_6 : Window := ⟨0x2092ac89d17ba7daa24009bdbf864536f9000,301,301,298,[⟨-0x1,a1,a9⟩,⟨-0x1,a2,a10⟩]⟩
def g_m11_6 : Window := ⟨0x2092ac89d17ba7daa24009bdbf864536f9000,300,303,301,[⟨0x1,a1,a2⟩,⟨0x1,a1,a11⟩,⟨-0x1,a2,a12⟩]⟩
def g_m01_8 : Window := ⟨0x2f6b4952e23cc65111e80e594c9009e002a02ecbbb6a2000,347,345,342,[⟨-0x1,a1,a13⟩,⟨-0x1,a2,a14⟩]⟩
def g_m11_8 : Window := ⟨0x4bdedbb7d0613d4e830ce3c21419a9666a99e4792bdd000,343,341,338,[⟨0x1,a1,a2⟩,⟨0x1,a1,a15⟩,⟨-0x1,a2,a16⟩]⟩
def g_m01_10 : Window := ⟨0x1b2d3a8872288f0b3bcd29cb257a3c9bd7847cbcfb5cff9bac4d60e5c3cb68d161e3a6a21c48b023f3ac0bce9a8817aece2400e4c45a4b86a1eaf9dd2559cfc42d56af36ffefa1c1b419c5b1132042bb834ec42720be2a366567f223faaaf1076b58e4b2451b9766680421f6f8a80b9993cccc02d029624c3136b7488480c8c59c66fc1494dd9e552d3346ebcf5105a410b5a84930fa4c347d71c324ce960d8ccdead0e2ecb552d24f72c9f06181b018102eff74e0ec5f52af6dcaa162679fcae9505475bca3473edfa40e29881e2a40cda13b4ef34a4a95d513174241e4925d78c2882b3d910b92d25be8f98f79e5737ce97b000,2111,2110,2107,[⟨-0x1,a1,a17⟩,⟨-0x1,a2,a18⟩]⟩
def g_m11_10 : Window := ⟨0xca80,168,2,2,[⟨0x1,a1,a2⟩,⟨0x1,a1,a19⟩,⟨-0x1,a2,a20⟩]⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem check_g_m01_1 : g_m01_1.ok = true := by decide +kernel
theorem zero_g_m01_1 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m01_1.terms x z=0 := g_m01_1.vanishes x z hx hz check_g_m01_1

theorem check_g_m11_1 : g_m11_1.ok = true := by decide +kernel
theorem zero_g_m11_1 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m11_1.terms x z=0 := g_m11_1.vanishes x z hx hz check_g_m11_1

theorem check_g_m01_3 : g_m01_3.ok = true := by decide +kernel
theorem zero_g_m01_3 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m01_3.terms x z=0 := g_m01_3.vanishes x z hx hz check_g_m01_3

theorem check_g_m11_3 : g_m11_3.ok = true := by decide +kernel
theorem zero_g_m11_3 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m11_3.terms x z=0 := g_m11_3.vanishes x z hx hz check_g_m11_3

theorem check_g_m01_6 : g_m01_6.ok = true := by decide +kernel
theorem zero_g_m01_6 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m01_6.terms x z=0 := g_m01_6.vanishes x z hx hz check_g_m01_6

theorem check_g_m11_6 : g_m11_6.ok = true := by decide +kernel
theorem zero_g_m11_6 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m11_6.terms x z=0 := g_m11_6.vanishes x z hx hz check_g_m11_6

theorem check_g_m01_8 : g_m01_8.ok = true := by decide +kernel
theorem zero_g_m01_8 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m01_8.terms x z=0 := g_m01_8.vanishes x z hx hz check_g_m01_8

theorem check_g_m11_8 : g_m11_8.ok = true := by decide +kernel
theorem zero_g_m11_8 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m11_8.terms x z=0 := g_m11_8.vanishes x z hx hz check_g_m11_8

theorem check_g_m01_10 : g_m01_10.ok = true := by decide +kernel
theorem zero_g_m01_10 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m01_10.terms x z=0 := g_m01_10.vanishes x z hx hz check_g_m01_10

theorem check_g_m11_10 : g_m11_10.ok = true := by decide +kernel
theorem zero_g_m11_10 {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :
    listValue g_m11_10.terms x z=0 := g_m11_10.vanishes x z hx hz check_g_m11_10


end RKResearch.Certified.SDIRK9DualFitPilot
