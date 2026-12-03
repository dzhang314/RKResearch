module

public import RKCert.ReviewedNative.SDIRK8SecondFeedLocked

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

theorem actual_two_taps {H : ℕ} (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀k,A k k=g) (no : ∀q,¬Steps (edgeMatrix A g) b (H+1) q)
    {z j i : Fin (s+1)} (src : (forwardProfile no).Alone 0 z) (head : (forwardProfile no).Alone 1 j)
    (ai : (forwardProfile no).active i) (li : (forwardProfile no).level i=2) :
    let t:=nodes A j-g
    let v:=2*g^2*t*(3*t-2*g)/feedCoefficient g t
    t≠0 ∧ feedCoefficient g t≠0 ∧ 3*t≠2*g ∧ v≠0 ∧
      edgeMatrix A g i j=v ∧ edgeMatrix A g i z=2*t-v := by
  let D:=forwardProfile no
  let t:=nodes A j-g
  let N:=edgeMatrix A g
  let v:=2*g^2*t*(3*t-2*g)/feedCoefficient g t
  obtain ⟨nt,ci,read⟩:=physical_second_feed o w lo g nz hd no src head ai li
  have unit:=locked_scalar nz nt read
  have eq : N i j=v:=(eq_div_iff unit).2 read
  have arr : Arrives N 2 i:=by
    have a : Arrives N (D.level i) i:=incoming_attained H i
    rwa [li] at a
  have hit:=D.previous_tap head ai li arr
  have valid : 3*t≠2*g:=by
    intro bad
    have z0 : 3*t-2*g=0:=sub_eq_zero.mpr bad
    change N i j*feedCoefficient g t=2*g^2*t*(3*t-2*g) at read
    rw [z0,mul_zero] at read
    exact mul_ne_zero hit unit read
  have total:=sum_at_two src head ai li
  have h : (N *ᵥ 1) i=2*t:=by
    rw [←shift_is_first_power]
    change nodes A i-g*1=2*t
    simpa only [mul_one] using ci
  change (N *ᵥ 1) i=N i z+N i j at total
  rw [h,eq] at total
  exact ⟨nt,unit,valid,eq.symm.trans_ne hit,eq,(eq_sub_iff_add_eq).2 total.symm⟩

end RKResearch.Certified.Graded.CubicReads
