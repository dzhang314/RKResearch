module

public import RKCert.ReviewedNative.DIRK11EarlyRadauRows
public import RKCert.ReviewedNative.DIRK11RadauGhostQuadrature

@[expose] public section

/-! The precise ratio of the two Radau coordinates of the five-ghost
generator is forced by one quadratic scalar test. No D360 polynomial
expansion, or explicit individual ghost masses, are necessary. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

private noncomputable def ratioLinear (a : K) : K[X] := X-1+C (2/3)*C (1-a)
private noncomputable def ratioTest (a : K) : K[X] := (X-1)*ratioLinear a
private noncomputable def ratioPrimitive (a : K) : K[X] :=
  C (1/3)*((X-1)^3+C (1-a)*(X-1)^2)

private theorem line_degree : (X-1 : K[X]).natDegree=1 := by
  simpa only [C_1] using natDegree_X_sub_C (1:K)

private theorem ratioLinear_degree (a : K) : (ratioLinear a).natDegree≤1 := by
  unfold ratioLinear
  rw [←C_mul]
  exact (natDegree_add_le _ _).trans (max_le (by rw [line_degree]) (by simp only [natDegree_C]; decide))

private theorem ratioTest_degree (a : K) : (ratioTest a).natDegree≤2 := by
  apply natDegree_mul_le.trans
  simpa only [line_degree] using Nat.add_le_add_left (ratioLinear_degree a) 1

private theorem ratioPrimitive_degree (a : K) : (ratioPrimitive a).natDegree≤3 := by
  apply (natDegree_C_mul_le _ _).trans
  exact (natDegree_add_le _ _).trans (max_le
    (by simp [natDegree_pow,line_degree]) ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow,line_degree])))

private theorem ratioPrimitive_derivative (a : K) :
    derivative (ratioPrimitive a)=ratioTest a := by
  have c2 : C (2/3:K)=2*C (1/3:K) := by
    rw [←C_ofNat,←C_mul]
    congr 1
    ring
  have c3 : 3*C (1/3:K)=1 := by
    rw [←C_ofNat,←C_mul,show (3:K)*(1/3)=1 by norm_num,C_1]
  simp only [ratioPrimitive,ratioTest,ratioLinear,derivative_mul,derivative_C,
    derivative_pow,derivative_add,derivative_sub,derivative_X,derivative_one,sub_zero,
    mul_one,zero_mul,zero_add,Nat.reduceSub,Nat.cast_ofNat,c2,C_ofNat]
  calc
    _ = (X-1)*(X-1+2*C (1/3:K)*C (1-a)) + (3*C (1/3:K)-1)*(X-1)^2 := by ring
    _ = _ := by rw [c3,sub_self,zero_mul,add_zero]

private theorem ratioPrimitive_one (a : K) : (ratioPrimitive a).eval 1=0 := by
  simp [ratioPrimitive]

private theorem ratioPrimitive_a (a : K) : (ratioPrimitive a).eval a=0 := by
  simp [ratioPrimitive]
  ring

private theorem ratioTest_value (a u : K) :
    (ratioTest a).eval (1-(1-a)*u)=-(1-a)^2/3*((2-3*u)*u) := by
  simp [ratioTest,ratioLinear]
  ring

omit [Field K] [CharZero K] in
private theorem pair_sum {R : Type*} [AddCommMonoid R] (f : ι→R) (i j : ι)
    (ij : i≠j) (off : ∀ k, k≠i → k≠j → f k=0) :
    ∑ k, f k = f i+f j := by
  classical
  calc
    _ = ∑ k ∈ ({i,j}:Finset ι), f k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      exact off k (by intro e; exact hk (by simp [e])) (by intro e; exact hk (by simp [e]))
    _ = _ := Finset.sum_pair ij

/-- The same δ/Γ ghost-mass coupling which yields the seventh and
eighth ghost moments also forces the exact tied-row ratio. The
three old ghost roots are the only support exclusions needed. -/
theorem barycentric_radau_ratio
    {b g t : ι→K} {o : ι} (S : SupportGeometry b g t o)
    (a x y eps : K) (Γ δ : K[X]) (a1 : a≠1)
    (Γdeg : Γ.natDegree≤3) (dd : δ.natDegree≤6) (dder : (derivative δ).natDegree≤5)
    (delta0 : δ.eval 0=0)
    (rs : x+y=6/5) (rp : x*y=3/10)
    (tx : t (S.ghost 3)=1-(1-a)*x) (ty : t (S.ghost 4)=1-(1-a)*y)
    (gapx : ∀ i, i≠S.ghost 3 → t i≠t (S.ghost 3))
    (gapy : ∀ i, i≠S.ghost 4 → t i≠t (S.ghost 4))
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (ghost : ∀ q : K[X], q.natDegree≤7 → quad g t q=0)
    (locations : ∀ i, b i=0 ∨ t i=a ∨ t i=1 ∨ (derivative δ).eval (t i)=0)
    (coupled : ∀ i, (g i*Γ.eval (t i)-b i*(δ-eps • (X*J4)).eval (t i)) *
      (radauPair a x y).eval (t i)*(t i-1)=0)
    (ghostOrigin : ∀ j, S.ghost j≠o)
    (ghostUnweighted : ∀ j, b (S.ghost j)=0)
    (old : ∀ j, j≠3 → j≠4 → Γ.eval (t (S.ghost j))=0)
    (Γx : Γ.eval (t (S.ghost 3))≠0) :
    S.barycentric (S.ghost 3)=earlyRho x y*S.barycentric (S.ghost 4) := by
  classical
  let ix := S.ghost 3
  let iy := S.ghost 4
  let f := ratioTest a
  let G := ratioPrimitive a
  let H := δ-eps • (X*J4)
  have ne : ix≠iy := by intro e; have := S.ghost.injective e; omega
  have source : integral01 (derivative δ*G)=0 := by
    rw [←pure _ (natDegree_mul_le.trans (by
      have := ratioPrimitive_degree a
      change G.natDegree≤3 at this
      omega)),quad_apply]
    apply Finset.sum_eq_zero
    intro i _
    rcases locations i with b0 | ai | oi | d0
    · simp [b0]
    · simp [ai,G,ratioPrimitive_a]
    · simp [oi,G,ratioPrimitive_one]
    · simp [d0]
  have integralD : integral01 (δ*f)=0 := by
    have hp := by_parts δ G
    change integral01 (δ*derivative (ratioPrimitive a))=_ at hp
    rw [ratioPrimitive_derivative,show ratioTest a=f from rfl,source,
      show G.eval 1=0 from ratioPrimitive_one a,delta0,mul_zero,zero_mul,sub_zero,sub_zero] at hp
    exact hp
  have integralJ : integral01 ((X*J4 : K[X])*f)=0 := by
    have eq : (X*J4 : K[X])*f=-(J4*weight*ratioLinear a) := by
      unfold f ratioTest weight
      ring
    rw [eq,map_neg,J4_orthogonal _ ((ratioLinear_degree a).trans_lt (by decide)),neg_zero]
  have hd : H.natDegree≤6 := by
    have j4 : (J4 : K[X]).natDegree≤4 := by
      unfold J4
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have := i.isLt; omega))
    have j5 : (X*J4 : K[X]).natDegree≤5 := natDegree_mul_le.trans (by simp; omega)
    unfold H
    exact (natDegree_sub_le _ _).trans
      (max_le dd (by rw [smul_eq_C_mul]; exact (natDegree_C_mul_le _ _).trans (by omega)))
  have pb : quad b t (H*f)=0 := by
    rw [pure _ (natDegree_mul_le.trans (by
      have h := ratioTest_degree a
      change f.natDegree≤2 at h
      omega))]
    unfold H
    rw [sub_mul,smul_mul_assoc,map_sub,map_smul,integralD,integralJ,smul_zero,sub_zero]
  have pg : quad g t (Γ*f)=0 := ghost _ (natDegree_mul_le.trans (by
    have h := ratioTest_degree a
    change f.natDegree≤2 at h
    omega))
  let err : ι→K := fun i => (g i*Γ.eval (t i)-b i*H.eval (t i))*f.eval (t i)
  have err0 : ∑ i, err i=0 := by
    simp only [err,sub_mul,Finset.sum_sub_distrib]
    have a1 : (∑ i, g i*Γ.eval (t i)*f.eval (t i))=quad g t (Γ*f) := by
      simp only [quad_apply,eval_mul,mul_assoc]
    have a2 : (∑ i, b i*H.eval (t i)*f.eval (t i))=quad b t (H*f) := by
      simp only [quad_apply,eval_mul,mul_assoc]
    rw [a1,a2,pg,pb,sub_zero]
  have xy := pair_sum err ix iy ne (by
    intro i hix hiy
    have cn : (radauPair a x y).eval (t i)≠0 := by
      simp only [radauPair,eval_mul,eval_sub,eval_X,eval_C,←tx,←ty]
      exact mul_ne_zero (sub_ne_zero.mpr (gapx i hix)) (sub_ne_zero.mpr (gapy i hiy))
    have hh := coupled i
    change (g i*Γ.eval (t i)-b i*H.eval (t i)) *
      (radauPair a x y).eval (t i)*(t i-1)=0 at hh
    have hh' : (g i*Γ.eval (t i)-b i*H.eval (t i))*(t i-1)=0 := by
      apply (mul_left_cancel₀ cn : _)
      rw [mul_zero,←hh]
      ring
    simp only [err,f,ratioTest,eval_mul,eval_sub,eval_X,eval_one,←mul_assoc,hh',zero_mul])
  rw [xy] at err0
  simp only [err,show b ix=0 from ghostUnweighted 3,show b iy=0 from ghostUnweighted 4,
    zero_mul,sub_zero,f,show t ix=_ from tx,show t iy=_ from ty,ratioTest_value] at err0
  let gx := g ix*Γ.eval (t ix)
  let gy := g iy*Γ.eval (t iy)
  have err1 : gx*(-(1-a)^2/3*((2-3*x)*x)) + gy*(-(1-a)^2/3*((2-3*y)*y))=0 := by
    dsimp only [gx,gy,ix,iy]
    simpa only [tx,ty,ix,iy] using err0
  have gyrel : gx*earlyRho x y+gy=0 := by
    obtain ⟨ny,_,dy⟩ := early_radau_denoms rs rp
    have a0 : 1-a≠0 := sub_ne_zero.mpr a1.symm
    have factor : (-(1-a)^2/3*((2-3*y)*y))≠0 :=
      mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ a0)) (by norm_num)) (mul_ne_zero dy ny)
    apply (mul_left_cancel₀ factor : _)
    rw [mul_zero,←err1]
    unfold earlyRho
    field_simp [ny,dy]
    ring
  let h := S.barycentric
  have hr : row (g*nodal t Γ) h=0 := by
    rw [polynomial_read g t h Γ 4 (by omega)]
    apply Finset.sum_eq_zero
    intro k hk
    rw [(mem_band.mp (S.barycentric_mem ghostOrigin ghostUnweighted)).2.2.2 _
      (by have := Finset.mem_range.mp hk; omega),mul_zero]
  have hsum : (∑ i, (g i*Γ.eval (t i))*h i)=0 := by
    simpa only [row_apply,dotProduct,Pi.mul_apply,nodal] using hr
  have hpair := pair_sum (fun i => (g i*Γ.eval (t i))*h i) ix iy ne (by
    intro i hx hy
    by_cases iss : i∈Set.range S.ghost
    · obtain ⟨j,rfl⟩ := iss
      rw [old j (fun e => hx (congrArg S.ghost e)) (fun e => hy (congrArg S.ghost e)),
        mul_zero,zero_mul]
    · rw [show h i=0 from S.barycentric_off i iss,mul_zero])
  rw [hpair] at hsum
  change gx*h ix+gy*h iy=0 at hsum
  have gy' : gy=-(gx*earlyRho x y) := eq_neg_of_add_eq_zero_right gyrel
  rw [gy'] at hsum
  have nx : gx≠0 := mul_ne_zero (S.ghostWeight 3).ne_zero Γx
  change h ix=earlyRho x y*h iy
  apply (mul_left_cancel₀ nx : _)
  apply sub_eq_zero.mp
  rw [←hsum]
  ring

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.barycentric_radau_ratio
