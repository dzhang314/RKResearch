module
public import ERKCleanReceiverRawPrefixMarker
public import ERKTwoLivingRawPrefixCubic
public import RKCert.ReviewedNative.GradedSeparation
import Mathlib.Tactic.Abel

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

private theorem raw_prefix_delta_two_paid
    (i : Fin (s+1)) (x : K) {P : K[X]} (pd : P.natDegree≤3)
    (pure : u-evalNodes A P∈zeroSpace A 3) (clean : ∀ v∈zeroSpace A 6,v i=0) :
    let d := diag (nodes A) u-x • u
    let D := (X-C x)*P
    mat A d i=(primitive D).eval (nodes A i) ∧
      mat A (diag (nodes A) d) i=(primitive (X*D)).eval (nodes A i) := by
  dsimp only
  have d4 : ((X-C x)*P).natDegree≤4 :=
    natDegree_mul_le_of_le (natDegree_X_sub_C_le x) pd
  have d5 : ((X:K[X])*((X-C x)*P)).natDegree≤5 :=
    natDegree_mul_le_of_le natDegree_X.le d4
  have pri := raw_prefix_delta_model x pure
  exact ⟨raw_prefix_clean_primitive d4 pri (by decide) clean,
    raw_prefix_clean_primitive d5 (raw_prefix_clock_mark pri) (by decide) clean⟩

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

/-- When the first living nonzero clock had exactly six earlier
nonorigin raw stages, the second distinct nonzero living clock
requires an intervening original zero-weight stage, with a nonzero
incoming tap and abscissa different from the first receiver's. -/
theorem clean_six_raw_first_requires_intervening_raw_for_second
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (pay : 4≤p)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A 6,v j=0)
    {i j : Fin (s+1)} (ij : i < j) (liveI : b i≠0) (liveJ : b j≠0)
    (xNZ : nodes A i≠0) (yNZ : nodes A j≠0) (xy : nodes A j≠nodes A i)
    (first : ∀ k < i,b k≠0 → nodes A k=0)
    (second : ∀ k < j,b k≠0 → nodes A k=0 ∨ nodes A k=nodes A i)
    (six : (originalInternalRawBefore b i).card=6) :
    ∃ r : Fin (s+1),i < r ∧ r < j ∧ b r=0 ∧ nodes A r≠nodes A i ∧ A j r≠0 := by
  classical
  obtain ⟨r,r0,ri,_,_,clock,tap,v,vg,loc⟩ :=
    clean_first_living_six_raw_localized_grade_three strict clean liveI xNZ first six
  have oBefore : (0:Fin (s+1)) < i := lt_of_le_of_lt (Fin.zero_le r) ri
  have v0 : v 0=0 := by
    rw [loc 0 oBefore,if_neg (Ne.symm r0)]
  obtain ⟨a,d,e,model⟩ := raw_prefix_genuine_cubic_model strict ho pay vg v0
  obtain ⟨aa,dd,en⟩ := raw_prefix_first_shape strict ri clock tap xNZ loc model (clean i liveI)
  rw [aa,dd] at model
  let x := nodes A i
  let D := diag (nodes A) v-x • v
  let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
  have adv := raw_prefix_delta_two_paid j x (raw_prefix_cubic_degree _ _ _) model (clean j liveJ)
  have atJ0 : mat A D j=(primitive ((X-C x)*P)).eval (nodes A j) := adv.1
  have atJ1 : mat A (diag (nodes A) D) j=
    (primitive (X*((X-C x)*P))).eval (nodes A j) := adv.2
  by_contra no
  have each (k : Fin (s+1)) : A j k*D k=0 := by
    by_cases later : j≤k
    · rw [strict j k later,zero_mul]
    have kj : k < j := lt_of_not_ge later
    by_cases early : k < i
    · have z : D k=0 := by
        change nodes A k*v k-x*v k=0
        rw [loc k early]
        by_cases same : k=r
        · rw [same,if_pos rfl,clock,sub_self]
        · rw [if_neg same,mul_zero,mul_zero,sub_self]
      rw [z,mul_zero]
    by_cases alive : b k≠0
    · have d0 : D k=0 := raw_prefix_delta_living_zero model (clean k alive) (second k kj alive)
      rw [d0,mul_zero]
    have raw : b k=0 := not_ne_iff.mp alive
    have late : i < k :=
      lt_of_le_of_ne (le_of_not_gt early) (fun eq=>liveI (by simpa only [eq] using raw))
    by_cases same : nodes A k=x
    · have d0 : D k=0 := by change nodes A k*v k-x*v k=0; rw [same,sub_self]
      rw [d0,mul_zero]
    · have nop : A j k=0 := by
        by_contra ak
        exact no ⟨k,late,kj,raw,same,ak⟩
      rw [nop,zero_mul]
  have m0 : mat A D j=0 := by
    change (∑ k : Fin (s+1),A j k*D k)=0
    exact Finset.sum_eq_zero (fun k _=>each k)
  have m1 : mat A (diag (nodes A) D) j=0 := by
    change (∑ k : Fin (s+1),A j k*(nodes A k*D k))=0
    apply Finset.sum_eq_zero
    intro k _
    rw [show A j k*(nodes A k*D k)=nodes A k*(A j k*D k) from by ring,each k,mul_zero]
  exact raw_prefix_cubic_two_distinct_live_moments_ne_zero e x (nodes A j) en yNZ xy
    (atJ0.symm.trans m0) (atJ1.symm.trans m1)

/-- In the same actual two-clock chronology, seven original
nonorigin raw predecessors are necessary by the second distinct
nonzero living clock, whether or not the first already has seven. -/
theorem clean_second_distinct_nonzero_living_has_seven_raw_predecessors
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (pay : 4≤p)
    (clean : ∀ j,b j≠0 → ∀ v∈zeroSpace A 6,v j=0)
    {i j : Fin (s+1)} (ij : i < j) (liveI : b i≠0) (liveJ : b j≠0)
    (xNZ : nodes A i≠0) (yNZ : nodes A j≠0) (xy : nodes A j≠nodes A i)
    (first : ∀ k < i,b k≠0 → nodes A k=0)
    (second : ∀ k < j,b k≠0 → nodes A k=0 ∨ nodes A k=nodes A i) :
    7≤(originalInternalRawBefore b j).card := by
  classical
  have subsets : originalInternalRawBefore b i⊆originalInternalRawBefore b j := by
    intro k atI
    obtain ⟨_,notOrigin,beforeI,raw⟩ := Finset.mem_filter.mp atI
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,notOrigin,beforeI.trans ij,raw⟩
  obtain ⟨B,w,sB,ord⟩ := clean_first_living_nonzero_order_on_original_raw_prefix
    strict clean liveI xNZ first
  have min := erk_even_midpoint_floor sB ord (q:=3) (by decide) (by decide)
  by_cases enough : 7≤(originalInternalRawBefore b i).card
  · exact enough.trans (Finset.card_le_card subsets)
  have six : (originalInternalRawBefore b i).card=6 := by omega
  obtain ⟨r,ir,rj,raw,_,_⟩ := clean_six_raw_first_requires_intervening_raw_for_second
    strict ho pay clean ij liveI liveJ xNZ yNZ xy first second six
  have r0 : r≠0 := ne_of_gt ((Fin.zero_le i).trans_lt ir)
  have beforeJ : r∈originalInternalRawBefore b j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,r0,rj,raw⟩
  have notI : r∉originalInternalRawBefore b i := by
    intro e
    exact (not_lt_of_ge ir.le) (Finset.mem_filter.mp e).2.2.1
  have sub : insert r (originalInternalRawBefore b i)⊆originalInternalRawBefore b j := by
    intro k mem
    rcases Finset.mem_insert.mp mem with rfl|old
    · exact beforeJ
    · exact subsets old
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem notI,six] at count
  exact count

#print axioms clean_six_raw_first_requires_intervening_raw_for_second
#print axioms clean_second_distinct_nonzero_living_has_seven_raw_predecessors

end
end RKResearch.Certified.Graded
end
