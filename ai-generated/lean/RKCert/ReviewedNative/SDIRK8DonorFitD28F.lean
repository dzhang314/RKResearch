module

public import RKCert.ReviewedNative.SDIRK8DonorFitD28FPage08

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
open QuadraticPackedRead IntegerPolyRootReplay AffineJet TwoSiteSquare
theorem fit {K : Type*} [Field K] [CharZero K] (g z : K) (p : Point cs g z) :
    let I:=chart cs rr g z
    Fit (pencil I.T I.g I.h I.j) (val v_root g z) := by
  let I:=chart cs rr g z
  change Fit (pencil I.T I.g I.h I.j) _
  have l:=h_fl g z p
  have h:=h_fq g z p
  have rel:=reflect_eq _ _ _ g z p.base ck_rootpaid
  have q:=reflect_eq _ _ _ g z p.base ck_qqunit
  have m:=reflect_eq _ _ _ g z p.base ck_rootunit
  have c : val v_fc g z=0:=by simp [v_fc,atom,val,Packing.read,eval]
  have r0 : val v_rootpaid g z=0:=by simp [v_rootpaid,atom,val,Packing.read,eval]
  have u : val v_rootunit g z=1:=by simp [v_rootunit,atom,val,Packing.read,eval]
  have v : val v_qqunit g z=1:=by simp [v_qqunit,atom,val,Packing.read,eval]
  simp only [r_rootpaid,plus_val,prod_val _ _ _ _ _ p.upper,r0,l,h] at rel
  simp only [r_qqunit,prod_val _ _ _ _ _ p.upper,v] at q
  simp only [r_rootunit,prod_val _ _ _ _ _ p.upper,u] at m
  refine ⟨(Program.fc_true I).trans ((h_fc g z p).symm.trans c),?_,?_,?_⟩
  · rw [Program.fq_true,←h]
    intro e
    rw [e,zero_mul] at q
    exact zero_ne_one q
  · rw [Program.fl_true,Program.fq_true]
    exact rel
  · intro e
    rw [e,zero_mul] at m
    exact zero_ne_one m

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.D28F
