module
public import ERKTwoLivingRawPrefixChronology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s p : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b u : Fin (s+1)→K}

private theorem raw_prefix_clean_primitive {m : ℕ} {P : K[X]} {i : Fin (s+1)}
    (d : P.natDegree≤m) (pure : u-evalNodes A P∈zeroSpace A m) (pay : m+1≤6)
    (clean : ∀ v∈zeroSpace A 6,v i=0) : mat A u i=(primitive P).eval (nodes A i) := by
  have first := mat_zeroSpace_charZero A m pure
  change mat A (u-evalNodes A P)∈zeroSpace A (m+1) at first
  rw [map_sub] at first
  have second := primitive_defect A P d
  have added := (zeroSpace A (m+1)).add_mem first second
  have sum : (mat A u-mat A (evalNodes A P))+
      (mat A (evalNodes A P)-evalNodes A (primitive P))=
      mat A u-evalNodes A (primitive P) := by abel
  rw [sum] at added
  exact sub_eq_zero.mp (clean _ (zeroSpace_mono A pay added))

private theorem raw_prefix_clock_product (P : K[X]) :
    evalNodes A (X*P)=diag (nodes A) (evalNodes A P) := by
  funext i
  simp only [evalNodes_apply,eval_mul,eval_X,diag_apply]

private theorem raw_prefix_clock_mark {m : ℕ} {P : K[X]}
    (pure : u-evalNodes A P∈zeroSpace A m) :
    diag (nodes A) u-evalNodes A (X*P)∈zeroSpace A (m+1) := by
  rw [raw_prefix_clock_product,←map_sub]
  exact diag_zeroSpace A m pure

private theorem raw_prefix_power_mark {P : K[X]} (pure : u-evalNodes A P∈zeroSpace A 3) (k : ℕ) :
    diag (fun i=> (nodes A i)^k) u-evalNodes A (X^k*P)∈zeroSpace A (3+k) := by
  induction k with
  | zero =>
    have e : diag (fun i=> (nodes A i)^0) u=u := by
      funext i
      simp only [diag_apply,pow_zero,one_mul]
    have r0 : ((X:K[X])^0)*P=P := by simp
    rw [e,r0]
    exact pure
  | succ k ih =>
    have next := raw_prefix_clock_mark ih
    have e : diag (nodes A) (diag (fun i=> (nodes A i)^k) u)=
      diag (fun i=> (nodes A i)^(k+1)) u := by
      funext i
      simp only [diag_apply,pow_succ',mul_assoc]
    rw [e,←mul_assoc,←pow_succ'] at next
    exact next

private theorem raw_prefix_cubic_coeffs (a : Fin 4→K) (j : Fin (s+1)) :
    coeffEval A 3 a j=a 0+a 1*nodes A j+a 2*(nodes A j)^2+a 3*(nodes A j)^3 := by
  rw [coeffEval_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,normTree_clockTree,Fin.sum_univ_succ]
  change a 0*(nodes A j)^0+(a 1*(nodes A j)^1+
    (a 2*(nodes A j)^2+(a 3*(nodes A j)^3+0)))=_
  ring

private theorem raw_prefix_genuine_cubic_model
    (strict : ∀ j k,j≤k → A j k=0) (ho : HasOrder p A b) (pay : 4≤p)
    (graded : u∈treeSpace A 3) (atOrigin : u 0=0) :
    ∃ a d e : K,u-evalNodes A (rawPrefixCubic a d e)∈zeroSpace A 3 := by
  rw [treeSpace_coeff_sup ho (q:=3) pay] at graded
  obtain ⟨_,⟨v,rfl⟩,w,wp,sum⟩ := Submodule.mem_sup.mp graded
  have origin : nodes A 0=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have w0 : w 0=0 := LinearMap.mem_ker.mp (origin_zeroSpace strict 3 wp)
  have value := congrFun sum (0:Fin (s+1))
  rw [Pi.add_apply,raw_prefix_cubic_coeffs,origin,atOrigin,w0] at value
  have v0 : v 0=0 := by simpa using value
  have e : coeffEval A 3 v=evalNodes A (rawPrefixCubic (v 1) (v 2) (v 3)) := by
    funext j
    rw [raw_prefix_cubic_coeffs,evalNodes_apply,v0]
    simp only [rawPrefixCubic,eval_add,eval_monomial,pow_one,zero_add]
  refine ⟨v 1,v 2,v 3,?_⟩
  rw [←sum,e,add_sub_cancel_left]
  exact wp

private theorem raw_prefix_single_primitive_value (strict : ∀ j k,j≤k → A j k=0)
    {i r : Fin (s+1)} (r0 : r < i) (clock : nodes A r=nodes A i)
    (loc : ∀ j < i,u j=if j=r then 1 else 0) (k : ℕ) :
    mat A (diag (fun j=>(nodes A j)^k) u) i=(nodes A i)^k*A i r := by
  classical
  change (∑ j : Fin (s+1),A i j*((nodes A j)^k*u j))=_
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · rw [loc r r0,if_pos rfl,clock,mul_one,mul_comm]
  · intro j _ ne
    by_cases prior : j < i
    · rw [loc j prior,if_neg ne,mul_zero,mul_zero]
    · rw [strict i j (le_of_not_gt prior),zero_mul]

private theorem raw_prefix_first_shape
    (strict : ∀ j k,j≤k → A j k=0) {i r : Fin (s+1)} {a d e : K}
    (ri : r < i) (cR : nodes A r=nodes A i) (tap : A i r≠0)
    (x0 : nodes A i≠0) (loc : ∀ j < i,u j=if j=r then 1 else 0)
    (pure : u-evalNodes A (rawPrefixCubic a d e)∈zeroSpace A 3)
    (clean : ∀ v∈zeroSpace A 6,v i=0) :
    a=e*(nodes A i)^2/5 ∧ d= -(e*nodes A i) ∧ e≠0 := by
  apply raw_prefix_cubic_first_three_moments_shape a d e (nodes A i) (A i r) x0 tap
  intro k hk
  have dx : ((X:K[X])^k).natDegree≤k := by rw [natDegree_pow,natDegree_X,mul_one]
  have degree : ((X:K[X])^k*rawPrefixCubic a d e).natDegree≤3+k := by
    exact (natDegree_mul_le_of_le dx (raw_prefix_cubic_degree a d e)).trans
      (by rw [Nat.add_comm])
  have m := raw_prefix_clean_primitive degree (raw_prefix_power_mark pure k) (by omega) clean
  exact m.symm.trans (raw_prefix_single_primitive_value strict ri cR loc k)

private theorem raw_prefix_delta_model {P : K[X]} (x : K)
    (pure : u-evalNodes A P∈zeroSpace A 3) :
    (diag (nodes A) u-x • u)-evalNodes A ((X-C x)*P)∈zeroSpace A 4 := by
  have h := raw_prefix_clock_mark pure
  have w := (zeroSpace A 4).smul_mem x
    (zeroSpace_mono A (by decide : 3≤4) pure)
  have l : (diag (nodes A) u-x • u)-evalNodes A ((X-C x)*P) =
    (diag (nodes A) u-evalNodes A (X*P))-x • (u-evalNodes A P) := by
    rw [sub_mul,map_sub,←smul_eq_C_mul,map_smul,smul_sub]
    abel
  rw [l]
  exact (zeroSpace A 4).sub_mem h w

private theorem raw_prefix_delta_living_zero
    {x a d e : K} {j : Fin (s+1)}
    (pure : u-evalNodes A (rawPrefixCubic a d e)∈zeroSpace A 3)
    (clean : ∀ v∈zeroSpace A 6,v j=0) (tag : nodes A j=0 ∨ nodes A j=x) :
    (diag (nodes A) u-x • u) j=0 := by
  have val : u j=(rawPrefixCubic a d e).eval (nodes A j) :=
    sub_eq_zero.mp (clean _ (zeroSpace_mono A (by decide : 3≤6) pure))
  change nodes A j*u j-x*u j=0
  rcases tag with z|atX
  · rw [val,z]
    simp [rawPrefixCubic]
  · rw [atX,sub_self]

private theorem raw_prefix_double_primitive_law (P : K[X]) :
    primitive (primitive P)=X*primitive P-primitive (X*P) := by
  induction P using Polynomial.induction_on' with
  | add F G hf hg =>
    simp only [map_add,mul_add,hf,hg]
    abel
  | monomial n a =>
    simp only [primitive_monomial,X_mul_monomial]
    rw [←monomial_sub]
    congr 1
    push_cast
    have nz1 : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have nz2 : (n:K)+1+1≠0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
    field_simp [nz1,nz2] <;> ring

/-- The double primitive is an exact repeated-endpoint hull.
No numerical order of x,y is used. -/
theorem raw_prefix_cubic_delta_double_primitive (e x y : K) :
    (primitive (primitive (((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e))).eval y=
      e*(y^3*(y-x)^3/30) := by
  rw [raw_prefix_double_primitive_law,eval_sub,eval_mul,eval_X,
    raw_prefix_cubic_delta_primitive_zero,raw_prefix_cubic_delta_primitive_one]
  ring

private theorem raw_prefix_actual_advance_model {m : ℕ} {P : K[X]}
    (dd : P.natDegree≤m) (h : u-evalNodes A P∈zeroSpace A m) :
    mat A u-evalNodes A (primitive P)∈zeroSpace A (m+1) := by
  have first := mat_zeroSpace_charZero A m h
  change mat A (u-evalNodes A P)∈zeroSpace A (m+1) at first
  rw [map_sub] at first
  have second := primitive_defect A P dd
  have sum := (zeroSpace A (m+1)).add_mem first second
  have eq : (mat A u-mat A (evalNodes A P))+
      (mat A (evalNodes A P)-evalNodes A (primitive P))=
      mat A u-evalNodes A (primitive P) := by abel
  rwa [eq] at sum

private theorem raw_prefix_strict_advance_zero (strict : ∀ j k,j≤k → A j k=0)
    {i : Fin (s+1)} (h : ∀ k < i,u k=0) : mat A u i=0 := by
  change (∑ j : Fin (s+1),A i j*u j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases earlier : j < i
  · rw [h j earlier,mul_zero]
  · rw [strict i j (le_of_not_gt earlier),zero_mul]

/-- If exactly six nonorigin original raw predecessors pay the
first living nonzero receiver x, the second distinct living
nonzero receiver forces two distinct original raw stages strictly
between them. No assumption on an original terminal axis or
alignment or signs. -/
theorem clean_six_raw_first_requires_two_raw_before_second
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (pay : 4≤p)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A 6,v j=0)
    {i j : Fin (s+1)} (ij : i < j) (liveI : b i≠0) (liveJ : b j≠0)
    (xNZ : nodes A i≠0) (yNZ : nodes A j≠0) (xy : nodes A j≠nodes A i)
    (first : ∀ k < i,b k≠0 → nodes A k=0)
    (second : ∀ k < j,b k≠0 → nodes A k=0 ∨ nodes A k=nodes A i)
    (six : (originalInternalRawBefore b i).card=6) :
    ∃ a d : Fin (s+1), i < a ∧ a < d ∧ d < j ∧ b a=0 ∧ b d=0 := by
  classical
  by_contra none
  obtain ⟨l,il,lj,lo,_,_⟩ := clean_six_raw_first_requires_intervening_raw_for_second
    strict ho pay clean ij liveI liveJ xNZ yNZ xy first second six
  have one (k : Fin (s+1)) (ik : i < k) (kj : k < j) (raw : b k=0) : k=l := by
    rcases lt_trichotomy k l with left|same|right
    · exact (none ⟨k,l,ik,left,lj,raw,lo⟩).elim
    · exact same
    · exact (none ⟨l,k,il,right,kj,lo,raw⟩).elim
  obtain ⟨r,r0,ri,_,_,clock,tap,v,vg,loc⟩ :=
    clean_first_living_six_raw_localized_grade_three strict clean liveI xNZ first six
  have oBefore : (0:Fin (s+1)) < i := lt_of_le_of_lt (Fin.zero_le r) ri
  have v0 : v 0=0 := by rw [loc 0 oBefore,ite_eq_right (Ne.symm r0)]
  obtain ⟨a,d,e,model⟩ := raw_prefix_genuine_cubic_model strict ho pay vg v0
  obtain ⟨aa,dd,en⟩ := raw_prefix_first_shape strict ri clock tap xNZ loc model (clean i liveI)
  rw [aa,dd] at model
  let x := nodes A i
  let U := diag (nodes A) v-x • v
  let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
  let D := (X-C x)*P
  have d4 : D.natDegree≤4 :=
    natDegree_mul_le_of_le (natDegree_X_sub_C_le x) (raw_prefix_cubic_degree _ _ _)
  have Umodel : U-evalNodes A D∈zeroSpace A 4 := raw_prefix_delta_model x model
  have Lmodel : mat A U-evalNodes A (primitive D)∈zeroSpace A 5 :=
    raw_prefix_actual_advance_model d4 Umodel
  have zPrim : (primitive D).eval (0:K)=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have xPrim : (primitive D).eval x=0 := by
    change (primitive (((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e)).eval x=0
    rw [raw_prefix_cubic_delta_primitive_zero]
    simp
  have support (k : Fin (s+1)) (kj : k < j) (kl : k≠l) : U k=0 := by
    by_cases early : k < i
    · change nodes A k*v k-x*v k=0
      rw [loc k early]
      by_cases same : k=r
      · rw [same,ite_eq_left rfl,clock,sub_self]
      · rw [ite_eq_right same,mul_zero,mul_zero,sub_self]
    by_cases live : b k≠0
    · exact raw_prefix_delta_living_zero model (clean k live) (second k kj live)
    have raw : b k=0 := not_ne_iff.mp live
    have beyond : i < k := lt_of_le_of_ne (le_of_not_gt early) (fun e=>liveI (by simpa only [e] using raw))
    exact (kl (one k beyond kj raw)).elim
  have noFirstAdvance (k : Fin (s+1)) (kj : k < j) : mat A U k=0 := by
    by_cases lk : l < k
    · have live : b k≠0 := fun raw=>(ne_of_gt lk) (one k (il.trans lk) kj raw)
      have vL := raw_prefix_clean_primitive d4 Umodel (by decide) (clean k live)
      rcases second k kj live with zero|old
      · rw [vL,zero,zPrim]
      · rw [vL,old,xPrim]
    · exact raw_prefix_strict_advance_zero strict (fun m mk=>support m (mk.trans kj)
        (fun h=>lk (h ▸ mk)))
  have zero : mat A (mat A U) j=0 := raw_prefix_strict_advance_zero strict noFirstAdvance
  have d5 : (primitive D).natDegree≤5 := primitive_natDegree_le d4
  have content := raw_prefix_clean_primitive d5 Lmodel (by decide) (clean j liveJ)
  rw [zero] at content
  change 0=(primitive (primitive (((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e))).eval (nodes A j) at content
  rw [raw_prefix_cubic_delta_double_primitive] at content
  exact (mul_ne_zero en (div_ne_zero (mul_ne_zero (pow_ne_zero _ yNZ)
    (pow_ne_zero _ (sub_ne_zero.mpr xy))) (by norm_num))) content.symm

#print axioms raw_prefix_cubic_delta_double_primitive
#print axioms clean_six_raw_first_requires_two_raw_before_second

end
end RKResearch.Certified.Graded
end
