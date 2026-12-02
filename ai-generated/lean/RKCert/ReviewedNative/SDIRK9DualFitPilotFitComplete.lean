module

public import RKCert.ReviewedNative.SDIRK9DualFitPilotHardAxis
public import RKCert.ReviewedNative.SDIRK9DualFitPilotFitPage0
public import RKCert.ReviewedNative.SDIRK9DualFitPilotFitPage1
public import RKCert.ReviewedNative.SDIRK9DualFitPilotFitPage2
public import RKCert.ReviewedNative.SDIRK9DualFitPilotFitPage3
public import RKCert.ReviewedNative.SDIRK9DualFitPilotFitPage4
public import RKCert.ReviewedNative.SDIRK9DualFitPilotFitPage5

@[expose] public section

namespace RKResearch.Certified.SDIRK9DualFitPilot
open RKResearch.Certified.CubicTowerProductGate

def windows : List Window := [g_m01_1,g_m11_1,g_m01_3,g_m11_3,g_m01_6,g_m11_6,g_m01_8,g_m11_8,g_m01_10,g_m11_10,g_adjoint_3,g_adjoint_4,g_adjoint_6,g_adjoint_7,g_adjoint_8,g_adjoint_9,g_adjoint_10,g_adjoint_11,g_adjoint_12,g_actual_1,g_actual_2,g_actual_3,g_actual_4,g_actual_5,g_actual_6,g_actual_7,g_actual_8,g_actual_9,g_actual_10,g_actual_11,g_actual_12,g_actual_13]
theorem allChecked : windows.all Window.ok=true := by
  simp only [windows,List.all_cons,List.all_nil,Bool.true_and,check_g_m01_1,check_g_m11_1,check_g_m01_3,check_g_m11_3,check_g_m01_6,check_g_m11_6,check_g_m01_8,check_g_m11_8,check_g_m01_10,check_g_m11_10,check_g_adjoint_3,check_g_adjoint_4,check_g_adjoint_6,check_g_adjoint_7,check_g_adjoint_8,check_g_adjoint_9,check_g_adjoint_10,check_g_adjoint_11,check_g_adjoint_12,check_g_actual_1,check_g_actual_2,check_g_actual_3,check_g_actual_4,check_g_actual_5,check_g_actual_6,check_g_actual_7,check_g_actual_8,check_g_actual_9,check_g_actual_10,check_g_actual_11,check_g_actual_12,check_g_actual_13]

theorem allVanish {K : Type*} [Field K] [CharZero K] (x z : K)
    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0)
    (g : Window) (hg : g∈windows) : listValue g.terms x z=0 :=
  g.vanishes x z hx hz (List.all_eq_true.mp allChecked g hg)


end RKResearch.Certified.SDIRK9DualFitPilot
