module

public import RKCert.ReviewedNative.DIRK13HermitePolynomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

/-! Bind the real native graded theorem to the literal old/new fold and
its three physical copy rows. No extra high-degree tree data are used. -/
namespace RKResearch.Certified.Graded.DIRK13Hermite

open RKResearch FiniteRootedTree Polynomial
open scoped Polynomial Matrix FiniteRootedTree
open DualMoment11.Jacobi (primitive primitive_degree_le)
variable {α β : Type*} [Fintype α] [Fintype β]

abbrev old : (Sum α β→ℝ) →ₗ[ℝ] (α→ℝ) where
  toFun v i := v (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev new : (Sum α β→ℝ) →ₗ[ℝ] (β→ℝ) where
  toFun v i := v (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] [Fintype β] in
@[simp] theorem old_apply (v : Sum α β→ℝ) (i : α) : old v i=v (.inl i) := rfl
omit [Fintype α] [Fintype β] in
@[simp] theorem new_apply (v : Sum α β→ℝ) (i : β) : new v i=v (.inr i) := rfl

abbrev cold (A : Matrix (Sum α β) (Sum α β) ℝ) : α→ℝ := old (nodes A)
abbrev cnew (A : Matrix (Sum α β) (Sum α β) ℝ) : β→ℝ := new (nodes A)
abbrev ynew (A : Matrix (Sum α β) (Sum α β) ℝ) : β→ℝ := 1-cnew A

noncomputable def excess (A : Matrix (Sum α β) (Sum α β) ℝ)
    (dec : (α→ℝ) →ₗ[ℝ] ℝ[X]) : (Sum α β→ℝ) →ₗ[ℝ] (β→ℝ) :=
  new-((ev (cnew A)).comp (dec.comp old))

@[simp] theorem excess_apply (A : Matrix (Sum α β) (Sum α β) ℝ)
    (dec : (α→ℝ) →ₗ[ℝ] ℝ[X]) (v : Sum α β→ℝ) :
    excess A dec v = new v-ev (cnew A) (dec (old v)) := rfl

def copies (a b d : α) (i : α) : Prop := i=a ∨ i=b ∨ i=d

def live (a b d : α) : Sum α β → Prop
  | .inl i => copies a b d i
  | .inr _ => True

noncomputable abbrev Dactual (A : Matrix (Sum α β) (Sum α β) ℝ)
    (b : Sum α β→ℝ) (N : Matrix β β ℝ) (j : ℕ) : β→ℝ :=
  mat N.transpose (new (moment A b j))-((j+1:ℕ):ℝ)⁻¹ • new (moment A b (j+1))

structure Physical (A : Matrix (Sum α β) (Sum α β) ℝ)
    (Aold : Matrix α α ℝ) (N : Matrix β β ℝ) (dec : (α→ℝ) →ₗ[ℝ] ℝ[X])
    (b : Sum α β→ℝ) (G H : β→ℝ) (a e d : α) where
  decDegree : ∀ u, (dec u).natDegree≤5
  oldAction : ∀ v, old (mat A v)=mat Aold (old v)
  newAction : ∀ v, new (mat A v)=ev (cnew A) (primitive (dec (old v)))+mat N (excess A dec v)
  copyE : ∀ u i, copies a e d i → (dec u).eval (cold A i)=u i
  copyJ : ∀ u i, copies a e d i → (primitive (dec u)).eval (cold A i)=mat Aold u i
  weightSupport : ∀ i, ¬copies a e d i → b (.inl i)=0
  poly : CopyPay (cnew A) G H (ynew A) (cold A a) (cold A e) (cold A d)
  laws : ProbeLaws N G H (ynew A)
  reads : ReadLaws G H (ynew A) (Dactual A b N)
  quad : HasQuadratureOrder 13 b (nodes A)

section Assembly
variable {A : Matrix (Sum α β) (Sum α β) ℝ} {Aold : Matrix α α ℝ}
  {N : Matrix β β ℝ} {dec : (α→ℝ) →ₗ[ℝ] ℝ[X]} {b : Sum α β→ℝ}
  {G H : β→ℝ} {a e d : α}

namespace Physical
variable (F : Physical A Aold N dec b G H a e d)
include F

private theorem killCopies {j : ℕ} (hj : 6≤j) {f : ℝ[X]} (hf : f.natDegree≤j)
    (hz : ∀ i, copies a e d i → f.eval (cold A i)=0) {p : β→ℝ}
    (hp : p∈probes G H (ynew A) j) : row p (ev (cnew A) f)=0 :=
  F.poly.kill hj hf (hz a (.inl rfl)) (hz e (.inr (.inl rfl))) (hz d (.inr (.inr rfl))) hp

/-- The clock fold is literal multiplication plus a low polynomial
vanishing at the three copied physical coordinates. -/
theorem paid_C (v : Sum α β→ℝ) (p : β→ℝ) (hp : p∈P6 G H (ynew A)) :
    row p (excess A dec (nodes A*v))=row p ((1-ynew A)*excess A dec v) := by
  let f : ℝ[X] := X*dec (old v)-dec (old (nodes A*v))
  have eq : excess A dec (nodes A*v)=(1-ynew A)*excess A dec v+ev (cnew A) f := by
    ext i
    simp only [excess_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.one_apply,
      ev_fun,f,eval_sub,eval_mul,eval_X,new_apply]
    ring
  rw [eq,map_add,F.killCopies (by decide : 6≤6) (by
    have h0 : (X*dec (old v)).natDegree≤6 :=
      natDegree_mul_le_of_le (p:=(X:ℝ[X])) (by simp) (F.decDegree (old v))
    have h1 : (dec (old (nodes A*v))).natDegree≤6 := (F.decDegree _).trans (by decide)
    simpa only [f,max_self] using natDegree_sub_le_of_le h0 h1) (by
    intro i hi
    change (X*dec (old v)-dec (old (nodes A*v))).eval (cold A i)=0
    rw [eval_sub,eval_mul,eval_X,F.copyE (old v) i hi,F.copyE (old (nodes A*v)) i hi]
    simp only [cold,old_apply,Pi.mul_apply,sub_self]) hp,add_zero]

/-- Actual A application differs from new-block N by a copy-divisible
polynomial of degree at most six. -/
theorem paid_A (v : Sum α β→ℝ) (p : β→ℝ) (hp : p∈P6 G H (ynew A)) :
    row p (excess A dec (mat A v))=row p (mat N (excess A dec v)) := by
  let f := primitive (dec (old v))-dec (mat Aold (old v))
  have eq : excess A dec (mat A v)=mat N (excess A dec v)+ev (cnew A) f := by
    rw [excess_apply,F.newAction,F.oldAction]
    simp only [f,map_sub]
    abel
  rw [eq,map_add,F.killCopies (by decide : 6≤6) (by
    have h0 : (primitive (dec (old v))).natDegree≤6 :=
      (primitive_degree_le _).trans (by have := F.decDegree (old v); omega)
    have h1 : (dec (mat Aold (old v))).natDegree≤6 := (F.decDegree _).trans (by decide)
    simpa only [f,max_self] using natDegree_sub_le_of_le h0 h1) (by
    intro i hi
    change (primitive (dec (old v))-dec (mat Aold (old v))).eval (cold A i)=0
    rw [eval_sub,F.copyJ (old v) i hi,F.copyE (mat Aold (old v)) i hi,sub_self]) hp,add_zero]

/-- Any literal zero on all live coordinates projects to a silent
copy-divisible polynomial, independently of the other old coordinates. -/
theorem paid_mask {v : Sum α β→ℝ} (hv : ∀ i, live a e d i → v i=0)
    (p : β→ℝ) (hp : p∈P6 G H (ynew A)) : row p (excess A dec v)=0 := by
  have n0 : new v=0 := by ext i; exact hv (.inr i) trivial
  rw [excess_apply,n0,zero_sub,←map_neg]
  exact F.killCopies (by decide : 6≤6) (by simpa using (F.decDegree (old v)).trans (by decide : 5≤6))
    (fun i hi => by
      rw [eval_neg,F.copyE (old v) i hi,old_apply,hv (.inl i) hi,neg_zero]) hp

/-- The power alias vanishes at each actual copy and spends only its
own degree, not the decoder's worst-case degree beyond this range. -/
theorem paid_power (j : ℕ) (hj : 6≤j) (p : β→ℝ)
    (hp : p∈probes G H (ynew A) j) : row p (excess A dec ((nodes A)^j))=0 := by
  have eq : excess A dec ((nodes A)^j)=ev (cnew A) (X^j-dec (old ((nodes A)^j))) := by
    rw [excess_apply,map_sub,ev_pow]
    rfl
  rw [eq]
  have h0 : (X^j : ℝ[X]).natDegree≤j := by
    simpa only [mul_one] using natDegree_pow_le_of_le j (by simp : (X:ℝ[X]).natDegree≤1)
  have h1 : (dec (old ((nodes A)^j))).natDegree≤j := (F.decDegree _).trans (by omega)
  exact F.killCopies hj (by simpa only [max_self] using natDegree_sub_le_of_le h0 h1)
    (fun i hi => by
      rw [eval_sub,eval_pow,eval_X,F.copyE (old ((nodes A)^j)) i hi]
      simp only [cold,old_apply,Pi.pow_apply,sub_self]) hp

private theorem decompose (v : Sum α β→ℝ) (f : ℝ[X]) (r : β→ℝ) (j : ℕ)
    (ho : ∀ i, copies a e d i → old v i = f.eval (cold A i))
    (hn : new v=ev (cnew A) f+r) :
    row (moment A b j) v=row (moment A b j) (ev (nodes A) f)+row (new (moment A b j)) r := by
  simp only [row_apply,dotProduct,Fintype.sum_sum_type]
  have oldEq : ∑ i : α, moment A b j (.inl i)*v (.inl i) =
      ∑ i : α, moment A b j (.inl i)*ev (nodes A) f (.inl i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : copies a e d i
    · exact congrArg ((moment A b j (.inl i))*·) (ho i h)
    · simp only [moment,Pi.mul_apply,F.weightSupport i h,zero_mul]
  rw [oldEq,add_assoc]
  congr 1
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hni := congrFun hn i
  change v (.inr i)=(ev (cnew A) f i)+r i at hni
  rw [hni,mul_add]
  rfl

omit F [Fintype α] in
private theorem transRow (N : Matrix β β ℝ) (v w : β→ℝ) :
    row (mat N.transpose w) v=row w (mat N v) := by
  rw [row_apply,row_apply,mat_apply,mat_apply,←Matrix.dotProduct_transpose_mulVec N v w,
    dotProduct_comm]

/-- Literal full weighted reflected primitive difference. Its scalar
part includes all three old output weights, not a new-block surrogate. -/
theorem paid_reverse (j : ℕ) (hj : j≤5) (v : Sum α β→ℝ) :
    row (moment A b j) (mat A v) = ((j+1:ℕ):ℝ)⁻¹*row (moment A b (j+1)) v +
      row (Dactual A b N j) (excess A dec v) := by
  have Hv := F.decompose v (dec (old v)) (excess A dec v) (j+1)
    (fun i hi => (F.copyE _ i hi).symm) (by rw [excess_apply]; abel)
  have Ha := F.decompose (mat A v) (primitive (dec (old v))) (mat N (excess A dec v)) j
    (fun i hi => by rw [F.oldAction,F.copyJ _ i hi]) (F.newAction v)
  rw [Ha,Hv,scalarPrimitiveIBP A b F.quad j hj _ (F.decDegree _)]
  have hs (u w x : β→ℝ) : row (u-w) x=row u x-row w x := by
    simp only [row_apply,sub_dotProduct]
  have hm (r : ℝ) (u w : β→ℝ) : row (r • u) w=r*row u w := by
    simp only [row_apply,smul_dotProduct,smul_eq_mul]
  rw [Dactual,hs,hm,transRow]
  ring


/-- The actual polynomial-fold adapter. Only the true low visible
normalized defect property is a remaining internal-tree premise. -/
def toFold (low : ∀ v∈zeroSpace A 6, ∀ i, live a e d i → v i=0) :
    FoldChecks A b N (excess A dec) G H (ynew A) (Dactual A b N) where
  live := live a e d
  weightSupport := by
    intro i hi
    cases i with
    | inl k => exact F.weightSupport k hi
    | inr k => exact (hi trivial).elim
  lowVisible := low
  lowExcess := fun v hv p hp => F.paid_mask (low v hv) p hp
  laws := F.laws
  reads := F.reads
  reverse := F.paid_reverse
  imageA := F.paid_A
  imageC := F.paid_C
  imageProduct := by
    intro u v hu p hp
    exact F.paid_mask (fun i hi => by simp only [Pi.mul_apply,hu i hi,zero_mul]) p hp
  scalarExcess := fun j hj _ p hp => F.paid_power j hj p hp
  quadrature := F.quad

end Physical
end Assembly
end RKResearch.Certified.Graded.DIRK13Hermite

#print axioms RKResearch.Certified.Graded.DIRK13Hermite.Physical.toFold
