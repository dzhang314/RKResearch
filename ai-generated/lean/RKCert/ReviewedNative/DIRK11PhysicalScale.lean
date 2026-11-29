module

public import RKCert.ReviewedNative.DIRK11TiedLiteralIngress

@[expose] public section

/-! The real physical clock is U=zX and the physical action is z Nᵀ.
This bridge transforms actual sparse reverse reads, retaining the
origin exception in V and all polynomial degree caps. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix

noncomputable def rebase (z : ℝ) (P : ℝ[X]) := P.comp (C z⁻¹*X)

theorem rebase_eval (z : ℝ) (nz : z≠0) (P : ℝ[X]) (u : ℝ) :
    (rebase z P).eval (z*u)=P.eval u := by
  simp only [rebase,eval_comp,eval_mul,eval_C,eval_X]
  rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]

theorem rebase_cap (z : ℝ) (P : ℝ[X]) :
    (rebase z P).natDegree≤P.natDegree := by
  unfold rebase
  refine natDegree_comp_le.trans ?_
  calc
    _ ≤ P.natDegree*1 := Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (by simp))
    _ = _ := Nat.mul_one _

theorem rebase_monomial (z a : ℝ) (n : ℕ) :
    rebase z (monomial n a)=monomial n (a*(z⁻¹)^n) := by
  simp only [rebase,monomial_comp,mul_pow,←map_pow,C_mul_X_pow_eq_monomial,C_mul_monomial]

theorem primitive_rebase (z : ℝ) (nz : z≠0) (P : ℝ[X]) (u : ℝ) (k : ℕ) :
    (primitive ((rebase z P)*X^k)).eval (z*u)=z^(k+1)*(primitive (P*X^k)).eval u := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [show rebase z (p+q)=rebase z p+rebase z q by simp [rebase,add_comp],
      add_mul,map_add,eval_add,ihp,ihq,mul_add]
  | monomial n a =>
    rw [rebase_monomial,show (X:ℝ[X])^k=monomial k 1 by
      rw [←C_mul_X_pow_eq_monomial,C_1,one_mul]]
    simp only [monomial_mul_monomial,mul_one,primitive_monomial,eval_monomial]
    have e : ((z⁻¹)^n)*(z*u)^(n+k+1)=z^(k+1)*u^(n+k+1) := by
      rw [mul_pow,show n+k+1=n+(k+1) by omega,pow_add z n]
      calc
        _ = ((z⁻¹)^n*z^n)*(z^(k+1)*u^(n+(k+1))) := by ring
        _ = _ := by rw [←mul_pow,inv_mul_cancel₀ nz,one_pow,one_mul]
    calc
      _ = (((n+k+1:ℕ):ℝ)⁻¹)*a*((z⁻¹)^n*(z*u)^(n+k+1)) := by ring
      _ = _ := by rw [e]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def physicalClock (z : ℝ) (x : ι→ℝ) : ι→ℝ := fun i => z*x i
noncomputable def physicalAction (z : ℝ) (N : Matrix ι ι ℝ) : Matrix ι ι ℝ := z • N.transpose
noncomputable def hclock (z : ℝ) : ℝ[X] := X*J4.comp (C z*X)

theorem hclock_eval (z u : ℝ) : (hclock z).eval u=u*(J4:ℝ[X]).eval (z*u) := by
  simp [hclock,eval_comp]

theorem hclock_physical (z u : ℝ) :
    z*(hclock z).eval u=(X*(J4:ℝ[X])).eval (z*u) := by rw [hclock_eval]; simp [mul_assoc]

omit [DecidableEq ι] in
theorem reverse_scaled (N : Matrix ι ι ℝ) (v x : ι→ℝ) (z : ℝ) (k : ℕ) (i : ι) :
    mat (physicalAction z N).transpose (v*(physicalClock z x)^k) i =
      z^(k+1)*mat N (v*x^k) i := by
  simp only [physicalAction,physicalClock,mat,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,pow_succ]
  ring

/-- Reverse weighted monomial equations in the X chart transport into
the exact physical TiedSource weighted equations without any resampling. -/
theorem physical_weighted (z : ℝ) (nz : z≠0) (N : Matrix ι ι ℝ) (b g x : ι→ℝ)
    (k : ℕ) (F : ℝ[X]) (Fd : F.natDegree≤k-2) (F0 : k<2→F=0)
    (eq : ∀ i, mat N (b*x^k) i = (((k+1:ℕ):ℝ)⁻¹)*(b i*x i^(k+1))+g i*F.eval (x i)) :
    ∃ G : ℝ[X], (k<2→G=0) ∧ G.natDegree≤k-2 ∧
      mat (physicalAction z N).transpose (b*(physicalClock z x)^k) =
        (((k+1:ℕ):ℝ)⁻¹) • (b*(physicalClock z x)^(k+1))+g*nodal (physicalClock z x) G := by
  refine ⟨z^(k+1) • rebase z F, ?_, ?_, ?_⟩
  · intro h
    rw [F0 h]
    simp [rebase]
  · rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((rebase_cap _ _).trans Fd)
  · ext i
    rw [reverse_scaled,eq]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,nodal,
      physicalClock,eval_smul,rebase_eval z nz,mul_pow]
    ring

/-- The reverse signed-source reads carry exactly one possible origin
coordinate and acquire the coefficient z^k ν on the physical Jacobi factor. -/
theorem physical_V (z : ℝ) (nz : z≠0) (N : Matrix ι ι ℝ) (b g x : ι→ℝ) (o : ι)
    (P T : ℝ[X]) (k : ℕ) (ν : ℝ) (Td : T.natDegree≤k+1) (ν0 : k<2→ν=0)
    (eq : ∀ i, i≠o → mat N ((g-b*nodal x P)*x^k) i =
      g i*T.eval (x i)-b i*(primitive (P*X^k)).eval (x i)+ν*b i*(hclock z).eval (x i)) :
    ∃ H : ℝ[X], ∃ ν' e : ℝ, H.natDegree≤k+1 ∧ (k<2→ν'=0) ∧
      mat (physicalAction z N).transpose ((g-b*nodal (physicalClock z x) (rebase z P))*
        (physicalClock z x)^k) =
          g*nodal (physicalClock z x) H-b*nodal (physicalClock z x) (primitive (rebase z P*X^k))+
            ν' • (b*nodal (physicalClock z x) (X*J4))+e • Pi.single o 1 := by
  let U := physicalClock z x
  let A := physicalAction z N
  let H := z^(k+1) • rebase z T
  let ν' := z^k*ν
  let v := mat A.transpose ((g-b*nodal U (rebase z P))*U^k)
  let w := g*nodal U H-b*nodal U (primitive (rebase z P*X^k))+ν' • (b*nodal U (X*J4))
  refine ⟨H,ν',v o-w o,?_,?_,?_⟩
  · dsimp [H]
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((rebase_cap _ _).trans Td)
  · intro h
    simp [ν',ν0 h]
  · change v=w+(v o-w o) • Pi.single o 1
    ext i
    by_cases hi : i=o
    · subst i
      simp
    · simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne hi,smul_eq_mul,mul_zero,add_zero]
      have p : nodal U (rebase z P)=nodal x P := by
        ext j
        exact rebase_eval z nz P (x j)
      unfold v
      rw [p,reverse_scaled,eq i hi]
      simp only [w,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,nodal,
        H,ν',U,physicalClock,eval_smul,smul_eq_mul,rebase_eval z nz,primitive_rebase z nz,
        ←hclock_physical,pow_succ]
      ring

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.physical_weighted
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.physical_V
