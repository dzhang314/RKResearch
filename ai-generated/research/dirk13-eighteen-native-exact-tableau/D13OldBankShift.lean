module

public import D13OldBankTrace
public import D13OldBankCopies

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Old

open RKResearch FiniteRootedTree Polynomial DIRK13Hermite DIRK13Density
open scoped Polynomial Matrix BigOperators FiniteRootedTree
open DualMoment11.Jacobi (primitive primitive_monomial primitive_at_zero derivative_primitive)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

def scalePoly (a : ℝ) : P→ₗ[ℝ] P where
  toFun p := p.comp (a⁻¹ • X)
  map_add' _ _ := add_comp
  map_smul' _ _ := smul_comp _ _ _

def ratio (r : Fin 4→ℝ) : ℝ := oldCopyB r/oldCopyA r
def actualOldA (r : Fin 4→ℝ) : M8old := oldCopyA r • normA (ratio r)
def actualOldC (r : Fin 4→ℝ) : V8old := oldCopyA r • normC (ratio r)
def actualOldD (r : Fin 4→ℝ) : V8old→ₗ[ℝ] P :=
  (scalePoly (oldCopyA r)).comp (normDecoder (ratio r))

theorem actual_old_tri (r : Fin 4→ℝ) : (actualOldA r).IsLowerTriangular := by
  intro i j h
  simp [actualOldA,normA_lower _ h]

theorem actualOld_degree (r : Fin 4→ℝ) (v : V8old) : (actualOldD r v).natDegree≤5 := by
  have e : (((oldCopyA r)⁻¹:ℝ) • X:P).natDegree≤1 :=
    (natDegree_smul_le ..).trans (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul (normDecoder_degree _ _) e).trans (by decide))

theorem old_copy_clocks (r : Fin 4→ℝ) (a0 : oldCopyA r≠0) :
    actualOldC r 0=0 ∧ actualOldC r 5=oldCopyA r ∧ actualOldC r 7=oldCopyB r := by
  have sn : oldCopyA r*(oldCopyB r/oldCopyA r)=oldCopyB r := by
    field_simp
  refine ⟨?_,?_,?_⟩ <;> simp [actualOldC,normC,ratio,Pi.smul_apply,smul_eq_mul,sn]

theorem actualOld_rowsum (r : Fin 4→ℝ) (P0 : OldPoles (ratio r)) :
    nodes (actualOldA r)=actualOldC r := by
  have e := norm_A_power0 (ratio r) P0
  simp only [pow_zero,pow_one,div_one,mat_apply] at e
  simp [actualOldA,actualOldC,Matrix.smul_mulVec,e]

theorem actualOld_one (r : Fin 4→ℝ) (P0 : OldPoles (ratio r)) :
    actualOldD r 1=1 := by
  have e := normDecoder_pow (ratio r) P0 0 (by decide)
  simp only [pow_zero] at e
  change (normDecoder (ratio r) 1).comp ((oldCopyA r)⁻¹ • X)=1
  rw [e,one_comp]

private theorem eval_norm_coef (z : ℝ) (v : V8old) (c : ℝ) :
    (normDecoder z v).eval c=∑ k : Fin 6,(normD z *ᵥ v) k*c^k.val := by
  change (coefficientPoly (normD z *ᵥ v)).eval c=_
  simp [coefficientPoly_eq,pOf,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]

private theorem eval_norm_prim (z : ℝ) (v : V8old) (c : ℝ) :
    (primitive (normDecoder z v)).eval c=
      ∑ k : Fin 6,(normD z *ᵥ v) k*(c^(k.val+1)/((k.val+1:ℕ):ℝ)) := by
  change (primitive (coefficientPoly (normD z *ᵥ v))).eval c=_
  rw [coefficientPoly_eq]
  unfold pOf
  rw [map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [C_mul_X_pow_eq_monomial,primitive_monomial,eval_monomial]
  ring

theorem norm_copy_e (z : ℝ) (P0 : OldPoles z) (v : V8old) (i : Fin 8) (hi : copies 0 5 7 i) :
    (normDecoder z v).eval (normC z i)=v i := by
  let f := (leval (normC z i)).comp (normDecoder z)
  have e : f=(LinearMap.proj i : V8old→ₗ[ℝ]ℝ) := by
    apply (Pi.basisFun ℝ (Fin 8)).ext
    intro j
    rw [Pi.basisFun_apply]
    change (normDecoder z (Pi.single j 1)).eval (normC z i)= (Pi.single j 1 : V8old) i
    rw [eval_norm_coef,Matrix.mulVec_single_one]
    simp only [Matrix.col_apply,Pi.single_apply]
    rcases hi with g|g|g <;> subst i
    · simpa only [eq_comm] using norm_copyEval0 z P0 j
    · simpa only [eq_comm] using norm_copyEval5 z P0 j
    · simpa only [eq_comm] using norm_copyEval7 z P0 j
  exact congrArg (fun F : V8old→ₗ[ℝ]ℝ=>F v) e

theorem norm_copy_j (z : ℝ) (P0 : OldPoles z) (v : V8old) (i : Fin 8) (hi : copies 0 5 7 i) :
    (primitive (normDecoder z v)).eval (normC z i)=mat (normA z) v i := by
  let f := (leval (normC z i)).comp (primitive.comp (normDecoder z))
  let g := (LinearMap.proj i).comp (mat (normA z))
  have e : f=g := by
    apply (Pi.basisFun ℝ (Fin 8)).ext
    intro j
    rw [Pi.basisFun_apply]
    change (primitive (normDecoder z (Pi.single j 1))).eval (normC z i)=
      (normA z *ᵥ Pi.single j 1) i
    rw [eval_norm_prim,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    simp only [Matrix.col_apply]
    rcases hi with e|e|e <;> subst i
    · exact norm_copyJ0 z P0 j
    · exact norm_copyJ5 z P0 j
    · exact norm_copyJ7 z P0 j
  exact congrArg (fun F : V8old→ₗ[ℝ]ℝ=>F v) e

private theorem primitive_homogeneity (a : ℝ) (p : P) :
    (primitive p).comp (a • X)=a • primitive (p.comp (a • X)) := by
  let F := (primitive p).comp (a • X)-a • primitive (p.comp (a • X))
  have d : F.derivative=0 := by
    simp only [F,derivative_sub,derivative_comp,derivative_smul,derivative_X,
      derivative_primitive,smul_mul_assoc,one_mul,sub_self]
  have z : F.eval 0=0 := by
    simp [F,eval_sub,eval_comp,eval_smul,eval_X,primitive_at_zero]
  have f := eq_C_of_derivative_eq_zero d
  rw [(coeff_zero_eq_eval_zero F).trans z,map_zero] at f
  exact sub_eq_zero.mp f

theorem physical_old_copy_e (r : Fin 4→ℝ) (a0 : oldCopyA r≠0) (P0 : OldPoles (ratio r))
    (v : V8old) (i : Fin 8) (hi : copies 0 5 7 i) :
    (actualOldD r v).eval (actualOldC r i)=v i := by
  let a := oldCopyA r
  change ((normDecoder (ratio r) v).comp (a⁻¹ • X)).eval (a*normC (ratio r) i)=_
  rw [eval_comp,eval_smul,eval_X,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ a0,one_mul]
  exact norm_copy_e _ P0 v i hi

theorem physical_old_copy_j (r : Fin 4→ℝ) (a0 : oldCopyA r≠0) (P0 : OldPoles (ratio r))
    (v : V8old) (i : Fin 8) (hi : copies 0 5 7 i) :
    (primitive (actualOldD r v)).eval (actualOldC r i)=mat (actualOldA r) v i := by
  let a := oldCopyA r
  let f := normDecoder (ratio r) v
  let c := normC (ratio r) i
  have e := congrArg (fun p : P=>a • p) (primitive_homogeneity a⁻¹ f)
  rw [smul_smul,mul_inv_cancel₀ a0,one_smul] at e
  change (primitive (f.comp (a⁻¹ • X))).eval (a*c)=_
  rw [←e,eval_smul,eval_comp,eval_smul,eval_X,smul_eq_mul,smul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ a0,one_mul]
  have b := norm_copy_j _ P0 v i hi
  change (primitive f).eval c=mat (normA (ratio r)) v i at b
  rw [b]
  simp [actualOldA,mat_apply,Matrix.smul_mulVec,smul_eq_mul,a]

private theorem scaled_copy_hull (r : Fin 4→ℝ) (a0 : oldCopyA r≠0) :
    (copyHull 0 1 (ratio r)).comp ((oldCopyA r)⁻¹ • X)=
      ((oldCopyA r)⁻¹)^3 • actualB r := by
  let a := oldCopyA r
  let b := oldCopyB r
  have f0 : (X-C (0:ℝ)).comp (a⁻¹ • X)=a⁻¹ • (X-C 0) := by
    simp [sub_comp]
  have f1 : (X-C (1:ℝ)).comp (a⁻¹ • X)=a⁻¹ • (X-C a) := by
    rw [sub_comp,X_comp,C_comp,smul_sub,smul_eq_C_mul (p:=C a),←map_mul,inv_mul_cancel₀ a0]
  have f2 : (X-C (ratio r)).comp (a⁻¹ • X)=a⁻¹ • (X-C b) := by
    rw [sub_comp,X_comp,C_comp,smul_sub,smul_eq_C_mul (p:=C b),←map_mul]
    have t : ratio r=a⁻¹*b := by simp only [ratio,a,b,div_eq_mul_inv,mul_comm]
    rw [t]
  change (copyHull 0 1 (ratio r)).comp (a⁻¹ • X)=(a⁻¹)^3 • copyHull 0 a b
  rw [copyHull,copyHull,mul_comp,mul_comp,f0,f1,f2,smul_mul_smul_comm,smul_mul_smul_comm]
  norm_num [pow_succ]

theorem scaled_restore_source (r : Fin 4→ℝ) (a0 : oldCopyA r≠0) :
    (dMode (ratio r)).comp ((oldCopyA r)⁻¹ • X)=
      ((oldCopyA r)⁻¹)^5 • restoreSource r := by
  let a := oldCopyA r
  have f : (((copyHull 0 1 (ratio r))^2).comp (a⁻¹ • X))=
      (a⁻¹)^6 • restorePoly r := by
    rw [pow_comp,scaled_copy_hull r a0,smul_pow,←pow_mul]
    rfl
  have D := congrArg derivative f
  have d : a⁻¹ • ((dMode (ratio r)).comp (a⁻¹ • X))=(a⁻¹)^6 • restoreSource r := by
    simpa only [derivative_comp,derivative_smul,derivative_X,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,dMode,restoreSource] using D
  have s := congrArg (fun p : P=>a • p) d
  rw [smul_smul,smul_smul,mul_inv_cancel₀ a0,one_smul] at s
  have zz : a*(a⁻¹)^6=(a⁻¹)^5 := by field_simp <;> ring
  rw [zz] at s
  exact s

theorem physical_old_trace (r : Fin 4→ℝ) (a0 : oldCopyA r≠0) (P0 : OldPoles (ratio r))
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤6) :
    ∃ μ : ℝ,actualOldD r (normTree (actualOldA r) t)=
      X^((t.order:ℕ)-1)+μ • restoreSource r := by
  let a := oldCopyA r
  let n := (t.order:ℕ)-1
  have k : normTree (actualOldA r) t=a^n • normTree (normA (ratio r)) t := by
    rw [normTree,actualOldA,Φ_smul]
    simp only [normTree,n,smul_smul,a]
    congr 1
    ring
  obtain ⟨b,eb⟩ := normDecoder_trace (ratio r) P0 t ht
  refine ⟨a^n*(b*(a⁻¹)^5),?_⟩
  rw [k,map_smul]
  change a^n • ((normDecoder (ratio r) (normTree (normA (ratio r)) t)).comp (a⁻¹ • X))=_
  rw [eb,add_comp,smul_comp,X_pow_comp,smul_pow,scaled_restore_source r a0]
  simp only [smul_add,smul_smul,mul_assoc]
  have z : a^n*(a⁻¹)^n=1 := by rw [←mul_pow,mul_inv_cancel₀ a0,one_pow]
  rw [z,one_smul]

#print axioms physical_old_copy_e
#print axioms physical_old_copy_j
#print axioms physical_old_trace

end
end RKResearch.Certified.Graded.DIRK13Old
