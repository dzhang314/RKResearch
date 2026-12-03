module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28FData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_g : Form:=G
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_g : check (poly cs) 3 1 r_g v_g=true:=by decide
theorem h_g {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_g g z=Program.g (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_g
  exact e.symm.trans (g_val g z)

def r_h : Form:=(H cs rr)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_h : check (poly cs) 182 1 r_h v_h=true:=by decide
theorem h_h {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_h g z=Program.h (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_h
  exact e.symm.trans (h_val cs rr g z)

def r_j : Form:=(J cs rr)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_j : check (poly cs) 183 1 r_j v_j=true:=by decide
theorem h_j {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_j g z=Program.j (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_j
  exact e.symm.trans (j_val cs rr g z p)

def r_m0 : Form:=(moment cs rr (.m 0))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_m0 : check (poly cs) 251 7 r_m0 v_m0=true:=by decide
theorem h_m0 {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_m0 g z=Program.m0 (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_m0
  exact e.symm.trans (moment_val cs rr g z p (.m 0))

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
