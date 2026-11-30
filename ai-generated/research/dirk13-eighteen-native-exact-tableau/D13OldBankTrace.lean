module

public import D13OldBankActions
public import D13OldBankDecode
public import RKCert.ReviewedNative.GradedPrefix
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Old

open RKResearch FiniteRootedTree Polynomial DIRK13Hermite DIRK13Density
open scoped Polynomial Matrix BigOperators FiniteRootedTree
open DualMoment11.Jacobi (primitive primitive_monomial)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

private theorem p_le_one (p : P) (d : p.natDegree≤1) :
    p=C (p.coeff 0)+C (p.coeff 1)*X := by
  nth_rewrite 1 [p.as_sum_range_C_mul_X_pow' (show p.natDegree < 2 by omega)]
  simp [Finset.sum_range_succ]

private theorem p_le_two (p : P) (d : p.natDegree≤2) :
    p=C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2 := by
  nth_rewrite 1 [p.as_sum_range_C_mul_X_pow' (show p.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]

private theorem old_mode_apply (z : ℝ) (P0 : OldPoles z) (n : Nat) (n0 : 0 < n) (n5 : n≤5)
    (p : P) (dp : p.natDegree≤n-4) (small : n≤3→p=0) :
    ∃ q : P,(n≤2→q=0) ∧ q.natDegree≤n-3 ∧
      (n:ℝ) • mat (normA z) ((normC z)^(n-1)+normH z*ev (normC z) p)=
        (normC z)^n+normH z*ev (normC z) q := by
  interval_cases n
  · refine ⟨0,fun _=>rfl,by simp,?_⟩
    rw [small (by decide)]
    simp only [show (1:ℕ)-1=0 by decide,map_zero,mul_zero,add_zero,pow_zero,pow_one,Nat.cast_one,one_smul]
    have e := norm_A_power0 z P0
    simpa only [pow_zero,pow_one,div_one] using e
  · refine ⟨0,fun _=>rfl,by simp,?_⟩
    rw [small (by decide)]
    simp only [map_zero,mul_zero,add_zero]
    change (2:ℝ) • mat (normA z) ((normC z)^1)=(normC z)^2
    rw [norm_A_power1 z P0]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    ring
  · refine ⟨C 3,fun h=>by omega,by simp,?_⟩
    rw [small (by decide)]
    simp only [map_zero,mul_zero,add_zero]
    change (3:ℝ) • mat (normA z) ((normC z)^2)=_
    rw [norm_A_power2 z P0]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.pow_apply,ev_fun,Pi.add_apply,Pi.mul_apply,eval_C]
    ring
  · let a := p.coeff 0
    let q : P := C (4*a*5/12)+C (6-4*a*14/12)*X
    refine ⟨q,fun h=>by omega, by unfold q; compute_degree!,?_⟩
    have he : normH z*ev (normC z) p=a • normH z := by
      funext i
      rw [eq_C_of_natDegree_le_zero (show p.natDegree≤0 by omega)]
      simp [a,mul_comm]
    rw [he,map_add,map_smul]
    change (4:ℝ) • (mat (normA z) ((normC z)^3)+a • mat (normA z) (normH z))=_
    rw [norm_A_power3 z P0,norm_A_mode0 z P0]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.pow_apply,Pi.mul_apply,ev_fun,
      q,eval_add,eval_mul,eval_C,eval_X]
    ring
  · let a := p.coeff 0
    let b := p.coeff 1
    let q : P := C (5*(7/40+a*5/12+b/16))+C (5*(-1-a*14/12))*X+
      C (5*(3-b*8/16))*X^2
    refine ⟨q,fun h=>by omega,by unfold q; compute_degree!,?_⟩
    have ee := p_le_one p (by omega)
    have he : normH z*ev (normC z) p=a • normH z+b • (normC z*normH z) := by
      funext i
      nth_rewrite 1 [ee]
      simp only [a,b,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,ev_fun,eval_add,eval_mul,eval_C,eval_X]
      ring
    rw [he,map_add,map_add,map_smul,map_smul]
    change (5:ℝ) • (mat (normA z) ((normC z)^4)+(a • mat (normA z) (normH z)+
      b • mat (normA z) (normC z*normH z)))=_
    rw [norm_A_power4 z P0,norm_A_mode0 z P0,norm_A_mode1 z P0]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.pow_apply,Pi.mul_apply,ev_fun,
      q,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    ring

/-- Genuine rooted old-bank deviations through size six, with the
sharp triangular degree budget. No checked rooted profile is assumed. -/
theorem old_profile (z : ℝ) (P0 : OldPoles z) (t : FiniteRootedTree) (ht : (t.order:ℕ)≤6) :
    ∃ p : P,((t.order:ℕ)≤3→p=0) ∧ p.natDegree≤(t.order:ℕ)-4 ∧
      normTree (normA z) t=(normC z)^((t.order:ℕ)-1)+normH z*ev (normC z) p := by
  induction t with
  | leaf => exact ⟨0,fun _=>rfl,by simp [order],by simp [order]⟩
  | butcherProduct l u ihl ihu =>
    let n := (l.order:ℕ)
    let m := (u.order:ℕ)
    have ap : ((l ◂ u).order:ℕ)=n+m := by simp [n,m,order]
    have n0 : 0 < n := l.order.pos
    have m0 : 0 < m := u.order.pos
    rw [ap] at ht ⊢
    obtain ⟨p,sp,dp,ep⟩ := ihl (by omega)
    obtain ⟨q,sq,dq,eq⟩ := ihu (by omega)
    change (n≤3→p=0) at sp
    change p.natDegree≤n-4 at dp
    change (m≤3→q=0) at sq
    change q.natDegree≤m-4 at dq
    change normTree (normA z) l=(normC z)^(n-1)+normH z*ev (normC z) p at ep
    change normTree (normA z) u=(normC z)^(m-1)+normH z*ev (normC z) q at eq
    obtain ⟨v,sv,dv,ev⟩ := old_mode_apply z P0 m m0 (by omega) q dq sq
    let h : P := X^m*p+X^(n-1)*v
    have cp : p=0 ∨ v=0 := by
      by_cases a : n≤3
      · exact Or.inl (sp a)
      · exact Or.inr (sv (by omega))
    refine ⟨h,?_,?_,?_⟩
    · intro hnm
      simp [h,sp (by omega : n≤3),sv (by omega : m≤2)]
    · have hp : (X^m*p).natDegree≤n+m-4 := by
        by_cases z0 : p=0
        · simp [z0]
        · have b : 4≤n := by by_contra w; exact z0 (sp (by omega))
          exact (natDegree_mul_le.trans (by simp only [natDegree_pow,natDegree_X,mul_one]; omega))
      have hv : (X^(n-1)*v).natDegree≤n+m-4 := by
        by_cases z0 : v=0
        · simp [z0]
        · have b : 3≤m := by by_contra w; exact z0 (sv (by omega))
          exact (natDegree_mul_le.trans (by simp only [natDegree_pow,natDegree_X,mul_one]; omega))
      simpa only [h,max_self] using natDegree_add_le_of_le hp hv
    · rw [SufficientFlags.normalized_join,ep,eq]
      change ((normC z)^(n-1)+normH z*DIRK13Hermite.ev (normC z) p) *
          ((m:ℝ) • mat (normA z) ((normC z)^(m-1)+normH z*DIRK13Hermite.ev (normC z) q))=_
      rw [ev]
      have b : n+m-1=(n-1)+m := by omega
      rw [b,pow_add]
      funext i
      rcases cp with pp|qq
      · simp only [h,pp,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,ev_fun,
          eval_add,eval_mul,eval_X,eval_pow,eval_zero,zero_mul,mul_zero,add_zero,zero_add] <;> ring
      · simp only [h,qq,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,ev_fun,
          eval_add,eval_mul,eval_X,eval_pow,eval_zero,zero_mul,mul_zero,add_zero,zero_add] <;> ring

def coefficientPoly : (Fin 6→ℝ)→ₗ[ℝ] P := Polynomial.ofFn 6

theorem coefficientPoly_eq (a : Fin 6→ℝ) : coefficientPoly a=pOf a := by
  simp only [coefficientPoly,Polynomial.ofFn_eq_sum_monomial,pOf,C_mul_X_pow_eq_monomial]

theorem coefficientPoly_degree (a : Fin 6→ℝ) : (coefficientPoly a).natDegree≤5 := by
  rw [coefficientPoly_eq]
  exact pOf_degree a

@[simp] theorem coefficient_single (j : Fin 6) : coefficientPoly (Pi.single j 1)=X^j.val := by
  simp [coefficientPoly_eq,pOf,Pi.single_apply]

def normDecoder (z : ℝ) : V8old→ₗ[ℝ] P := coefficientPoly.comp (Matrix.mulVecLin (normD z))

theorem normDecoder_degree (z : ℝ) (u : V8old) : (normDecoder z u).natDegree≤5 :=
  coefficientPoly_degree _

theorem normDecoder_pow (z : ℝ) (P0 : OldPoles z) (j : Nat) (hj : j≤5) :
    normDecoder z ((normC z)^j)=X^j := by
  let i : Fin 6 := ⟨j,by omega⟩
  change coefficientPoly (normD z *ᵥ (normC z)^i.val)=X^i.val
  rw [norm_decode_power z P0 i,coefficient_single]

/-- The actual old normalized decoder trace through true size six. -/
theorem normDecoder_trace (z : ℝ) (P0 : OldPoles z) (t : FiniteRootedTree) (ht : (t.order:ℕ)≤6) :
    ∃ e : ℝ, normDecoder z (normTree (normA z) t)=X^((t.order:ℕ)-1)+e • dMode z := by
  obtain ⟨p,_,dp,ep⟩ := old_profile z P0 t ht
  let a := p.coeff 0
  let b := p.coeff 1
  let c := p.coeff 2
  have pe := p_le_two p (by omega)
  have v : normH z*ev (normC z) p=a • ((normC z)^0*normH z)+
      b • ((normC z)^1*normH z)+c • ((normC z)^2*normH z) := by
    funext i
    nth_rewrite 1 [pe]
    simp only [a,b,c,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,smul_eq_mul,
      ev_fun,eval_add,eval_mul,eval_pow,eval_X,eval_C,pow_zero,pow_one,Pi.one_apply]
    ring
  refine ⟨c*modeCoef z,?_⟩
  rw [ep,map_add,normDecoder_pow z P0 _ (by omega),v,map_add,map_add,map_smul,map_smul,map_smul]
  have n0 : normDecoder z ((normC z)^0*normH z)=0 := by
    change coefficientPoly (normD z *ᵥ ((normC z)^0*normH z))=0
    rw [norm_decode_mode0 z P0,map_zero]
  have n1 : normDecoder z ((normC z)^1*normH z)=0 := by
    change coefficientPoly (normD z *ᵥ ((normC z)^1*normH z))=0
    rw [norm_decode_mode1 z P0,map_zero]
  have n2 : normDecoder z ((normC z)^2*normH z)=modeCoef z • dMode z := by
    change coefficientPoly (normD z *ᵥ ((normC z)^2*normH z))=_
    rw [norm_decode_mode2 z P0,map_smul,coefficientPoly_eq]
    exact congrArg (fun p : P=>modeCoef z • p) (dModeCoeffs_sound z)
  simp only [n0,n1,n2,smul_zero,add_zero,zero_add,smul_smul]

#print axioms old_profile
#print axioms normDecoder_trace

end
end RKResearch.Certified.Graded.DIRK13Old
