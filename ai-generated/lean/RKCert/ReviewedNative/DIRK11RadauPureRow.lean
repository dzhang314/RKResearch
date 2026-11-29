module

public import RKCert.ReviewedNative.DIRK11WeightedPrimitiveReads

@[expose] public section

/-! Exact three-tap square row at the first real pure stage a. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

def radauTap (x y : K) : K := (1/3-y/2)/(x*(x-y))

theorem radau_cardinals (x y : K)
    (sum : x+y=6/5) (prod : x*y=3/10)
    (nx : x≠0) (ny : y≠0) (nd : x≠y)
    (k : ℕ) (hk : k≤4) :
    radauTap x y * x^k+radauTap y x*y^k+(1/9)*(0:K)^k = ((k+1:ℕ):K)⁻¹ := by
  let M : ℕ→K := fun j => radauTap x y * x^j + radauTap y x * y^j
  have m1 : M 1=1/2 := by
    unfold M radauTap
    rw [pow_one,pow_one]
    field_simp [nx,ny,sub_ne_zero.mpr nd,sub_ne_zero.mpr nd.symm]
    ring
  have m2 : M 2=1/3 := by
    unfold M radauTap
    field_simp [nx,ny,sub_ne_zero.mpr nd,sub_ne_zero.mpr nd.symm]
    ring
  have xr : x^2=(6/5)*x-3/10 := by
    calc
      _ = (x+y)*x-x*y := by ring
      _ = _ := by rw [sum,prod]
  have yr : y^2=(6/5)*y-3/10 := by
    calc
      _ = (x+y)*y-x*y := by ring
      _ = _ := by rw [sum,prod]
  have step (j : ℕ) : M (j+2)=(6/5)*M (j+1)-(3/10)*M j := by
    simp only [M,pow_add,pow_one,xr,yr]
    ring
  have m0 : M 0=8/9 := by
    have r := step 0
    change M 2 = (6/5)*M 1-(3/10)*M 0 at r
    rw [m1,m2] at r
    apply (mul_left_cancel₀ (by norm_num : (3/10:K)≠0) : _)
    calc
      (3/10:K)*M 0 = (6/5)*(1/2)-(1/3) := by rw [r]; ring
      _ = _ := by norm_num
  have m3 : M 3=1/4 := by
    have r := step 1
    change M 3 = (6/5)*M 2-(3/10)*M 1 at r
    rw [r,m2,m1]
    norm_num
  have m4 : M 4=1/5 := by
    have r := step 2
    change M 4 = (6/5)*M 3-(3/10)*M 2 at r
    rw [r,m3,m2]
    norm_num
  change M k+(1/9)*(0:K)^k=((k+1:ℕ):K)⁻¹
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> norm_num [m0,m1,m2,m3,m4]

/-- This discharges the pure Radau primitive row of the native flag,
for any scaled physical clock γ. No order condition on other rows
is assumed. -/
theorem radau_pure_birth {ι : Type*} [Fintype ι] (A : Matrix ι ι K)
    (o a ix iy : ι) (γ x y : K)
    (sum : x+y=6/5) (prod : x*y=3/10)
    (nx : x≠0) (ny : y≠0) (nd : x≠y)
    (c₀ : nodes A o=0) (cₐ : nodes A a=γ)
    (cx : nodes A ix=γ*x) (cy : nodes A iy=γ*y)
    (tap : ∀ v : ι→K, mat A v a=
      γ*(radauTap x y*v ix+radauTap y x*v iy+(1/9)*v o))
    (j : ℕ) (hj : j≤4) : birth A j a=0 := by
  have z (j : ℕ) : (0:K)^j=γ^j*(0:K)^j := by rw [←mul_pow,mul_zero]
  have t := radau_cardinals x y sum prod nx ny nd j hj
  have h : γ*(radauTap x y*(γ*x)^j+radauTap y x*(γ*y)^j+
      (1/9)*(0:K)^j)=γ^(j+1)*(radauTap x y*x^j+radauTap y x*y^j+(1/9)*(0:K)^j) := by
    nth_rewrite 1 [z j]
    rw [mul_pow,mul_pow,pow_succ]
    ring
  simp only [birth,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tap,Pi.pow_apply,c₀,cₐ,cx,cy]
  rw [h,t]
  have nz : ((j+1:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  field_simp
  ring

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.radau_pure_birth
