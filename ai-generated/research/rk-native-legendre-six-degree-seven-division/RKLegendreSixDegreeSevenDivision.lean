module

public import RKLegendreFiveMomentLine

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial NativeMoments

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial of degree at most seven with five exact zero unit
moments and even one known common root with shifted Legendre six
is a multiple of this Legendre polynomial by an affine factor.
Only exact field arithmetic, elementary polynomial division,
and the five-moment line are used. -/
theorem degree_seven_unit_moments_legendre_affine
    {F : K[X]} (degree : F.natDegree≤7)
    (moments : ∀ k : Fin 5, (primitive (X^k.val*F)).eval 1=0)
    {x : K} (froot : F.eval x=0) (lroot : (minimumLegendreSix K).eval x=0) :
    ∃ Q : K[X], Q.natDegree≤1 ∧ F=Q*minimumLegendreSix K := by
  let L := minimumLegendreSix K
  let M := C ((924:K)⁻¹)*L
  have lc : L.coeff 6=924 := minimum_legendre_six_top_coeff
  have cn : (924:K)≠0 := by norm_num
  have ln : L.natDegree=6 := natDegree_eq_of_le_of_coeff_ne_zero
    minimum_legendre_six_nat_degree_le (by rw [lc]; exact cn)
  have lTop : L.leadingCoeff=924 := by rw [leadingCoeff,ln,lc]
  have invU : IsUnit ((924:K)⁻¹) := isUnit_iff_ne_zero.mpr (inv_ne_zero cn)
  have md : M.natDegree=6 := by
    change (C ((924:K)⁻¹)*L).natDegree=6
    rw [natDegree_C_mul_of_isUnit invU,ln]
  have mne : M≠1 := by intro h; rw [h,natDegree_one] at md; omega
  have mon : M.Monic := by
    change (C ((924:K)⁻¹)*L).leadingCoeff=1
    rw [leadingCoeff_C_mul_of_isUnit invU,lTop,inv_mul_cancel₀ cn]
  let Q := F /ₘ M
  let G := F %ₘ M
  have qr : Q.natDegree≤1 := by
    change (F /ₘ M).natDegree≤1
    rw [natDegree_divByMonic F mon,md]
    omega
  have gr : G.natDegree≤5 := by
    have h : G.natDegree<M.natDegree := natDegree_modByMonic_lt F mon mne
    omega
  have equation : G+M*Q=F := modByMonic_add_div F M
  have qa : Q=C (Q.coeff 1)*X+C (Q.coeff 0) :=
    eq_X_add_C_of_degree_le_one
      (degree_le_natDegree.trans (by exact_mod_cast qr))
  have shifted (k : Fin 5) : (primitive (X^k.val*(M*Q))).eval 1=0 := by
    let a := (924:K)⁻¹*Q.coeff 0
    let b := (924:K)⁻¹*Q.coeff 1
    have poly : X^k.val*(M*Q) =
         C a*(X^k.val*L)+C b*(X^(k.val+1)*L) := by
      calc
        X^k.val*(M*Q)=X^k.val*(M*(C (Q.coeff 1)*X+C (Q.coeff 0))) :=
          congrArg (fun q : K[X]=>X^k.val*(M*q)) qa
        _=C a*(X^k.val*L)+C b*(X^(k.val+1)*L) := by
          dsimp [M,a,b]
          rw [map_mul,map_mul,pow_succ]
          ring
    have bound : k.val+1<6 := by have := k.isLt; omega
    have z₀ : (primitive (X^k.val*L)).eval 1=0 :=
      minimum_legendre_six_primitive_moment ⟨k.val,by omega⟩
    have z₁ : (primitive (X^(k.val+1)*L)).eval 1=0 :=
      minimum_legendre_six_primitive_moment ⟨k.val+1,bound⟩
    simp only [poly,map_add,eval_add,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,z₀,z₁,
      smul_zero,add_zero]
  have gMom (k : Fin 5) : (primitive (X^k.val*G)).eval 1=0 := by
    have e := congrArg (fun P : K[X] => (primitive (X^k.val*P)).eval 1) equation
    simpa only [mul_add,map_add,eval_add,shifted k,add_zero,moments k] using e
  obtain ⟨a,shape⟩ := degree_five_unit_moments_legendre_line gr gMom
  have mz : M.eval x=0 := by
    change (C ((924:K)⁻¹)*L).eval x=0
    rw [eval_mul,show L.eval x=0 from lroot,mul_zero]
  have gz : G.eval x=0 := by
    have e := congrArg (fun P : K[X]=>P.eval x) equation
    simpa only [eval_add,eval_mul,mz,zero_mul,add_zero,froot] using e
  have ax : a=0 := by
    have e := congrArg (fun P : K[X]=>P.eval x) shape
    rw [gz,eval_mul,eval_C] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (minimum_legendre_five_ne_zero_at_six_root lroot)
  have g0 : G=0 := by rw [shape,ax,map_zero,zero_mul]
  refine ⟨C ((924:K)⁻¹)*Q,(natDegree_C_mul_le _ _).trans qr,?_⟩
  calc
    F=G+M*Q := equation.symm
    _=(C ((924:K)⁻¹)*Q)*minimumLegendreSix K := by rw [g0,zero_add]; dsimp [M,L]; ring

#print axioms degree_seven_unit_moments_legendre_affine

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
