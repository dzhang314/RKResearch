module
public import RKCert.ReviewedNative.PrefixRowModule
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
namespace RKResearch.Certified.PolynomialPrefixCongruence
open RKResearch FiniteRootedTree PrefixRowModule
open scoped Matrix BigOperators FiniteRootedTree Classical Polynomial
noncomputable section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A finite sequence of positive geometric powers with vector-valued
coefficients, which need not themselves belong to the submodule of
interest. -/
def geom {d : ℕ} (b : R) (m : ℕ) (c : Fin d → M) (j : ℕ) : M :=
  ∑ k,b^((m+k.val)*j) • c k

theorem geom_step {d : ℕ} (b : R) (m j : ℕ) (c : Fin (d+1) → M) :
    geom b (m+1) (fun k : Fin d => (b^(m+1+k.val)-b^m) • c k.succ) j =
    geom b m c (j+1)-b^m • geom b m c j := by
  unfold geom
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,smul_add]
  have h0 : b^((m+(0 : Fin (d+1)).val)*(j+1)) • c 0 =
      b^m • (b^((m+(0 : Fin (d+1)).val)*j) • c 0) := by
    simp only [Fin.val_zero,add_zero,Nat.mul_succ,pow_add,mul_smul]
    rw [smul_comm]
  rw [h0,add_sub_add_left_eq_sub,Finset.smul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ]
  have ha : m+i.val+1=m+1+i.val := by omega
  rw [show m+(i.val+1)=m+1+i.val by omega,Nat.mul_succ,pow_add]
  simp only [smul_sub,sub_smul,mul_smul]
  rw [smul_comm (b^m)]
  simp only [pow_add,mul_smul]

/-- A degree-d geometric sequence with no constant exponent, whose
first d+1 values lie in U, has d-th value in I•U whenever b∈I and
the starting exponent is positive. Elimination requires no divisions
and no membership hypothesis on the individual coefficients. -/
theorem geom_mem_ideal_smul (b : R) (I : Ideal R) (hb : b ∈ I)
    (U : Submodule R M) (d m : ℕ) (hm : 0 < m) (c : Fin d → M)
    (h : ∀ j,j≤d → geom b m c j ∈ U) :
    geom b m c d ∈ I • U := by
  induction d generalizing m with
  | zero => simp [geom]
  | succ d ih =>
    let c' (k : Fin d) := (b^(m+1+k.val)-b^m) • c k.succ
    have h' (j : ℕ) (hj : j≤d) : geom b (m+1) c' j ∈ U := by
      rw [show geom b (m+1) c' j = _ from geom_step b m j c]
      exact U.sub_mem (h _ (by omega)) (U.smul_mem _ (h _ (by omega)))
    have hG := ih (m+1) (by omega) c' h'
    rw [show geom b (m+1) c' d = _ from geom_step b m d c] at hG
    have hB : b^m • geom b m c d ∈ I • U :=
      Submodule.smul_mem_smul (I.pow_mem_of_mem hb m hm) (h _ (by omega))
    exact (sub_add_cancel (geom b m c (d+1)) _ ) ▸ (I • U).add_mem hG hB

/-- Polynomial values of degree at most d that all lie in U cannot
change their image modulo I•U under input 0 -> b^d, b∈I.
Only D+1 sampled values are needed and the coefficients need not
belong to U. -/
theorem polynomial_value_congruence (b : R) (I : Ideal R) (hb : b ∈ I)
    (U : Submodule R M) (d : ℕ) (v₀ : M) (c : Fin d → M)
    (h : v₀ ∈ U) (h' : ∀ j,j≤d → v₀+geom b 1 c j ∈ U) :
    geom b 1 c d ∈ I • U := by
  apply geom_mem_ideal_smul b I hb U d 1 (by decide) c
  intro j hj
  have he := U.sub_mem (h' j hj) h
  simpa using he

section Tableau
open Polynomial
variable {ι : Type*} [Fintype ι]

def pencil (A B : Matrix ι ι R) : Matrix ι ι R[X] :=
  Matrix.of (fun i j => C (A i j)+X*C (B i j))

theorem pencil_eval (A B : Matrix ι ι R) (x : R) :
    (pencil A B).map (evalRingHom x) = A+x • B := by
  ext i j
  change (C (A i j)+X*C (B i j)).eval x=A i j+x*B i j
  rw [eval_add,eval_mul,eval_C,eval_X,eval_C]

theorem pencil_degree (A B : Matrix ι ι R) (i j : ι) :
    (pencil A B i j).natDegree ≤ 1 := by
  change (C (A i j)+X*C (B i j)).natDegree ≤ 1
  apply (natDegree_add_le_of_le (m:=1) (n:=1) (by simp) ?_).trans le_rfl
  exact natDegree_mul_le.trans (by simpa only [natDegree_C,add_zero] using (natDegree_X_le : (X : R[X]).natDegree≤1))

theorem tree_pencil_degree (A B : Matrix ι ι R) (t : FiniteRootedTree) (i : ι) :
    (Φ t (pencil A B) i).natDegree ≤ t.order.val-1 := by
  induction t generalizing i with
  | leaf => simp [Φ]
  | butcherProduct t u ht hu =>
    have ht0 := t.order.pos
    have hu0 := u.order.pos
    have hsum :
        (∑ j,pencil A B i j * Φ u (pencil A B) j).natDegree ≤ u.order.val := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact natDegree_mul_le.trans (by have h1:=pencil_degree A B i j; have h2:=hu j; omega)
    change (Φ t (pencil A B) i * (∑ j,pencil A B i j*Φ u (pencil A B) j)).natDegree ≤ _
    simp only [order,PNat.add_coe]
    exact natDegree_mul_le.trans (by have h1:=ht i; omega)

theorem tree_pencil_eval (A B : Matrix ι ι R) (x : R) (t : FiniteRootedTree) (i : ι) :
    (Φ t (pencil A B) i).eval x = Φ t (A+x • B) i := by
  have h := congrFun (map_Φ (evalRingHom x) t (pencil A B)) i
  change (Φ t (pencil A B) i).eval x = Φ t ((pencil A B).map (evalRingHom x)) i at h
  rw [pencil_eval] at h
  exact h

def stagePencilCoeff (A B : Matrix ι ι R) (i : ι) (p k : ℕ) : Prefix R p :=
  fun t => (Φ t.val (pencil A B) i).coeff k

theorem stagePencil_constant (A B : Matrix ι ι R) (i : ι) (p : ℕ) :
    stagePencilCoeff A B i p 0 = stagePrefix A i p := by
  funext t
  change (Φ t.val (pencil A B) i).coeff 0 = _
  calc
    _ = (Φ t.val (pencil A B) i).eval 0 := coeff_zero_eq_eval_zero _
    _ = _ := by rw [tree_pencil_eval]; simp [stagePrefix]

/-- Exact stage-prefix evaluation as a vector polynomial in one scalar. -/
theorem stagePencil_expand (A B : Matrix ι ι R) (i : ι) (d : ℕ) (x : R) :
    stagePrefix (A+x • B) i (d+1) =
      stagePencilCoeff A B i (d+1) 0+
        ∑ k : Fin d,x^(k.val+1) • stagePencilCoeff A B i (d+1) (k.val+1) := by
  funext t
  change Φ t.val (A+x • B) i = _
  rw [←tree_pencil_eval]
  have hdeg : (Φ t.val (pencil A B) i).natDegree < d+1 := by
    have h := tree_pencil_degree A B t.val i
    have ht := t.property
    omega
  rw [eval_eq_sum_range' hdeg,←Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp [stagePencilCoeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,add_comm]

/-- A change of the stage matrix by b^(p−1) times an arbitrary matrix
changes all stage prefix rows only by I•U_p when b∈I. This is stronger
than ambient coordinatewise congruence. -/
theorem stage_prefix_congruence (A B : Matrix ι ι R) (i : ι) (d : ℕ)
    (I : Ideal R) (b : R) (hb : b ∈ I) :
    stagePrefix (A+b^d • B) i (d+1)-stagePrefix A i (d+1) ∈ I • feasible R (d+1) := by
  let c (k : Fin d) := stagePencilCoeff A B i (d+1) (k.val+1)
  have h (j : ℕ) : stagePrefix (A+b^j • B) i (d+1) =
      stagePrefix A i (d+1)+geom b 1 c j := by
    rw [stagePencil_expand,stagePencil_constant,geom]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [←pow_mul,Nat.mul_comm j (k.val+1),Nat.add_comm 1 k.val]
  rw [h,add_sub_cancel_left]
  exact polynomial_value_congruence b I hb _ d _ c (stagePrefix_mem A i _)
    (fun j hj => (h j) ▸ stagePrefix_mem (A+b^j • B) i _)


/-- Any finite sum of independently powered ideal perturbations gives
the same module-valued congruence. -/
theorem stage_prefix_congruence_sum {J : Type*} (S : Finset J)
    (A : Matrix ι ι R) (B : J → Matrix ι ι R) (a : J → R)
    (i : ι) (d : ℕ) (I : Ideal R) (ha : ∀ j∈S,a j∈I) :
    stagePrefix (A+∑ j∈S,(a j)^d • B j) i (d+1)-stagePrefix A i (d+1) ∈
      I • feasible R (d+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    let C := A+∑ k∈S,(a k)^d • B k
    have hC := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
    have hstep := stage_prefix_congruence C (B j) i d I (a j) (ha j (Finset.mem_insert_self _ _))
    have hsum := (I • feasible R (d+1)).add_mem hstep hC
    change (stagePrefix (C+(a j)^d • B j) i (d+1)-stagePrefix C i (d+1))+
      (stagePrefix C i (d+1)-stagePrefix A i (d+1)) ∈ _ at hsum
    rw [sub_add_sub_cancel] at hsum
    rw [Finset.sum_insert hj]
    have he : A+((a j)^d • B j+∑ k∈S,(a k)^d • B k)=C+(a j)^d • B j := by
      dsimp [C]; abel
    rw [he]
    exact hsum

/-- A polynomial-like selector divisible by x^d whose complement
is divisible by (1-x)^d. This is simply coprimality of the two powers. -/
theorem powered_selector (x : R) (d : ℕ) :
    ∃ a b : R, x^d*a+(1-x)^d*b=1 := by
  have h : IsCoprime x (1-x) := ⟨1,1,by ring⟩
  obtain ⟨a,b,hab⟩ := h.pow (m:=d) (n:=d)
  exact ⟨a,b,by simpa [mul_comm] using hab⟩

/-- Simultaneously patch a finite family of matrices of the same
width. Idempotent residues of the selectors can be supplied by CRT.
The conclusion is agreement in the intrinsic feasible module, not
only agreement of the ambient coordinates. -/
theorem patch_stage_prefixes {J : Type*} [Fintype J]
    (A : J → Matrix ι ι R) (I : J → Ideal R) (e : J → R) (d : ℕ)
    (he0 : ∀ i j,i≠j → e j∈I i) (he1 : ∀ i,1-e i∈I i) :
    ∃ B : Matrix ι ι R,
      (∀ i j,(∀ k,A k i j=0) → B i j=0) ∧
      ∀ k i,stagePrefix B i (d+1)-stagePrefix (A k) i (d+1) ∈
        I k • feasible R (d+1) := by
  classical
  choose u v h using fun k => powered_selector (e k) d
  -- Scalar multiplication binds more tightly than multiplication;
  -- explicitly use the product coefficient in the matrix sum.
  let B' : Matrix ι ι R := ∑ k,((e k)^d*u k) • A k
  refine ⟨B',?_,fun k i => ?_⟩
  · intro i j hz
    simp [B',Matrix.sum_apply,Matrix.smul_apply,hz]
  · let b (j : J) := if j=k then 1-e k else e j
    let C (j : J) : Matrix ι ι R := if j=k then (-v k) • A k else u j • A j
    have hb (j : J) : b j∈I k := by
      by_cases hj : j=k
      · simp [b,hj,he1]
      · simp [b,hj,he0 k j (Ne.symm hj)]
    have hp (j : J) : ((e j)^d*u j) • A j =
        (if j=k then A k else 0)+(b j)^d • C j := by
      by_cases h' : j=k
      · subst j
        simp only [if_pos rfl,b,C,←mul_smul]
        have hh : (e k)^d*u k=1+(1-e k)^d*(-v k) := by
          have h' := eq_sub_of_add_eq (h k)
          rw [h']
          ring
        rw [hh,add_smul,one_smul]; simp
      · simp [h',b,C,mul_smul]
    have he : B'=A k+∑ j,(b j)^d • C j := by
      dsimp only [B']
      simp_rw [hp,Finset.sum_add_distrib]
      simp
    rw [he]
    exact stage_prefix_congruence_sum Finset.univ (A k) C b i d (I k) (fun j _ => hb j)

end Tableau

end
end RKResearch.Certified.PolynomialPrefixCongruence
