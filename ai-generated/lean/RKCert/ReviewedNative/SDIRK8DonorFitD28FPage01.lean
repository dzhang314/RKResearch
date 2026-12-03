module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28FPage00

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
def r_m1 : Form:=(moment cs rr (.m 1))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_m1 : check (poly cs) 249 8 r_m1 v_m1=true:=by decide
theorem h_m1 {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_m1 g z=Program.m1 (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_m1
  exact e.symm.trans (moment_val cs rr g z p (.m 1))

def r_m2 : Form:=(moment cs rr (.m 2))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_m2 : check (poly cs) 254 9 r_m2 v_m2=true:=by decide
theorem h_m2 {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_m2 g z=Program.m2 (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_m2
  exact e.symm.trans (moment_val cs rr g z p (.m 2))

def r_m3 : Form:=(moment cs rr (.m 3))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_m3 : check (poly cs) 250 10 r_m3 v_m3=true:=by decide
theorem h_m3 {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_m3 g z=Program.m3 (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_m3
  exact e.symm.trans (moment_val cs rr g z p (.m 3))

def r_m4 : Form:=(moment cs rr (.m 4))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ck_m4 : check (poly cs) 254 10 r_m4 v_m4=true:=by decide
theorem h_m4 {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    val v_m4 g z=Program.m4 (chart cs rr g z) := by
  have e:=reflect_eq _ _ _ g z p.base ck_m4
  exact e.symm.trans (moment_val cs rr g z p (.m 4))

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
