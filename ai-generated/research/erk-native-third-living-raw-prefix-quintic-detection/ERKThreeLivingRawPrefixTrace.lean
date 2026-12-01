module
public import ERKThreeLivingRawSyzygyScalar
public import ERKTwoLivingRawPrefixDoubleAdvance
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

private def fiveStageTrace (ix : Fin 5→Fin (s+1)) :
    (Fin (s+1)→K) →ₗ[K] (Fin 5→K) where
  toFun v j := v (ix j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fiveLinearCombination {M : Type*} [AddCommGroup M] [Module K M]
    (v : Fin 5→M) : (Fin 5→K) →ₗ[K] M where
  toFun a := ∑ i,a i • v i
  map_add' a d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a d := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

omit [CharZero K] in
private theorem stage_clock_model {m : ℕ} {w : Fin (s+1)→K} {P : K[X]}
    (h : w-evalNodes A P∈zeroSpace A m) :
    diag (nodes A) w-evalNodes A (X*P)∈zeroSpace A (m+1) := by
  have shift : evalNodes A (X*P)=diag (nodes A) (evalNodes A P) := by
    funext j
    simp only [evalNodes_apply,eval_mul,eval_X,diag_apply]
  rw [shift,←map_sub]
  exact diag_zeroSpace A m h

private theorem stage_advance_model {m : ℕ} {w : Fin (s+1)→K} {P : K[X]}
    (d : P.natDegree≤m) (h : w-evalNodes A P∈zeroSpace A m) :
    mat A w-evalNodes A (primitive P)∈zeroSpace A (m+1) := by
  have first := mat_zeroSpace_charZero A m h
  change mat A (w-evalNodes A P)∈zeroSpace A (m+1) at first
  rw [map_sub] at first
  have added := (zeroSpace A (m+1)).add_mem first (primitive_defect A P d)
  have sum : (mat A w-mat A (evalNodes A P))+
      (mat A (evalNodes A P)-evalNodes A (primitive P))=
      mat A w-evalNodes A (primitive P) := by abel
  rwa [sum] at added

omit [CharZero K] in
private theorem strict_zero_advance (strict : ∀ i j,i≤j→A i j=0)
    {w : Fin (s+1)→K} {i : Fin (s+1)}
    (before : ∀ j < i,w j=0) : mat A w i=0 := by
  change (∑ j : Fin (s+1),A i j*w j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases early : j < i
  · rw [before j early,mul_zero]
  · rw [strict i j (le_of_not_gt early),zero_mul]

private def rawPrefixCubicFiveStages (A : Matrix (Fin (s+1)) (Fin (s+1)) K)
    (g : Fin (s+1)→K) : Fin 5→(Fin (s+1)→K) :=
  let D := diag (nodes A)
  ![g,D g,mat A g,D (D g),D (mat A g)]

private theorem raw_prefix_five_model_properties (a d e : K) (m : Fin 5) :
    (rawPrefixCubicFive a d e m).natDegree≤5 ∧
      (rawPrefixCubicFive a d e m).eval 0=0 := by
  let P := rawPrefixCubic a d e
  have d3 : P.natDegree≤3 := raw_prefix_cubic_degree _ _ _
  have d4 : (primitive P).natDegree≤4 := primitive_natDegree_le d3
  have z : P.eval 0=0 := by simp [P,rawPrefixCubic]
  have jz : (primitive P).eval 0=0 := by
    rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  fin_cases m
  · exact ⟨d3.trans (by decide),z⟩
  · change (X*P).natDegree≤5 ∧ (X*P).eval 0=0
    exact ⟨(natDegree_mul_le_of_le natDegree_X.le d3).trans (by decide),by simp⟩
  · exact ⟨d4.trans (by decide),jz⟩
  · change (X^2*P).natDegree≤5 ∧ (X^2*P).eval 0=0
    have z2 : ((X:K[X])^2).natDegree≤2 := by rw [natDegree_pow,natDegree_X,mul_one]
    exact ⟨natDegree_mul_le_of_le z2 d3,by simp⟩
  · change (X*primitive P).natDegree≤5 ∧ (X*primitive P).eval 0=0
    exact ⟨natDegree_mul_le_of_le natDegree_X.le d4,by simp⟩

private theorem raw_prefix_five_genuine_model {a d e : K} {g : Fin (s+1)→K}
    (h : g-evalNodes A (rawPrefixCubic a d e)∈zeroSpace A 3) (m : Fin 5) :
    rawPrefixCubicFiveStages A g m-evalNodes A (rawPrefixCubicFive a d e m)∈zeroSpace A 5 := by
  have c1 := stage_clock_model h
  have a1 := stage_advance_model (raw_prefix_cubic_degree a d e) h
  have c2 := stage_clock_model c1
  have ca := stage_clock_model a1
  fin_cases m
  · exact zeroSpace_mono A (by decide : 3≤5) h
  · exact zeroSpace_mono A (by decide : 4≤5) c1
  · exact zeroSpace_mono A (by decide : 4≤5) a1
  · change diag (nodes A) (diag (nodes A) g)-
      evalNodes A (X^2*rawPrefixCubic a d e)∈zeroSpace A 5
    simpa only [pow_two,mul_assoc] using c2
  · exact ca

private theorem raw_prefix_five_zero_before
    (strict : ∀ i j,i≤j→A i j=0) {g : Fin (s+1)→K} {r : Fin (s+1)}
    (h : ∀ j < r,g j=0) (m : Fin 5) (j : Fin (s+1)) (prior : j < r) :
    rawPrefixCubicFiveStages A g m j=0 := by
  have z0 := h j prior
  have z1 := strict_zero_advance strict (w:=g) (i:=j) (fun i hi=>h i (hi.trans prior))
  fin_cases m
  · exact z0
  · change (diag (nodes A) g) j=0
    rw [diag_apply,z0,mul_zero]
  · exact z1
  · change (diag (nodes A) (diag (nodes A) g)) j=0
    simp only [diag_apply,z0,mul_zero]
  · change (diag (nodes A) (mat A g)) j=0
    rw [diag_apply,z1,mul_zero]

/-- Before the earliest contributing late raw stage, the original
pure quintic evaluations already determine the entire pure quintic
column under the three-clock/eight-site geometry. This is a statement
about the original coordinates, not a relation only in a scalar model. -/
theorem raw_prefix_pure_five_detected_before_marker
    (strict : ∀ i j,i≤j→A i j=0)
    (clean : ∀ i,b i≠0 → ∀ u∈zeroSpace A 6,u i=0)
    {i j k r u v : Fin (s+1)} (ij : i < j) (jk : j < k)
    (li : b i≠0) (lj : b j≠0) (lk : b k≠0)
    (ix : nodes A i≠0) (jy : nodes A j≠0) (kz : nodes A k≠0)
    (yx : nodes A j≠nodes A i) (zx : nodes A k≠nodes A i) (zy : nodes A k≠nodes A j)
    (earlier : ∀ l < k,b l≠0 → nodes A l=0 ∨ nodes A l=nodes A i ∨ nodes A l=nodes A j)
    (raw : ∀ l,b l=0 → l < r ∨ l=r ∨ l=u ∨ l=v)
    {g : Fin (s+1)→K} {e : K} (en : e≠0) (gEarlier : ∀ l < r,g l=0)
    (gModel : g-evalNodes A (rawPrefixCubic (e*(nodes A i)^2/5) (-(e*nodes A i)) e)∈
      zeroSpace A 3)
    {w : Fin (s+1)→K} (pure : w∈zeroSpace A 5) (wEarlier : ∀ l < r,w l=0) :
    w=0 := by
  classical
  let x := nodes A i
  let stages := rawPrefixCubicFiveStages A g
  let polys := rawPrefixCubicFive (e*x^2/5) (-(e*x)) e
  let V := fiveLinearCombination (K:=K) stages
  let Q := fiveLinearCombination (K:=K) polys
  let T := fiveStageTrace (K:=K) ![r,u,v,i,j]
  let L := T.comp V
  have at_live {f : Fin (s+1)→K} {P : K[X]} (pm : f-evalNodes A P∈zeroSpace A 5)
      (l : Fin (s+1)) (live : b l≠0) : f l=P.eval (nodes A l) :=
    sub_eq_zero.mp (clean l live _ (zeroSpace_mono A (by decide : 5≤6) pm))
  have oldTraceZero {f : Fin (s+1)→K} {P : K[X]} (pm : f-evalNodes A P∈zeroSpace A 5)
      (p0 : P.eval 0=0) (left : ∀ l < r,f l=0) (trace : T f=0) :
      ∀ l < k,f l=0 := by
    intro l prior
    by_cases live : b l≠0
    · have xp : P.eval (nodes A i)=0 := (at_live pm i li).symm.trans (congrFun trace 3)
      have yp : P.eval (nodes A j)=0 := (at_live pm j lj).symm.trans (congrFun trace 4)
      rw [at_live pm l live]
      rcases earlier l prior live with h|h|h
      · rw [h,p0]
      · rw [h,xp]
      · rw [h,yp]
    rcases raw l (not_ne_iff.mp live) with h|h|h|h
    · exact left l h
    · rw [h]; exact congrFun trace 0
    · rw [h]; exact congrFun trace 1
    · rw [h]; exact congrFun trace 2
  have detected {f : Fin (s+1)→K} {P : K[X]} (pm : f-evalNodes A P∈zeroSpace A 5)
      (pd : P.natDegree≤5) (p0 : P.eval 0=0) (left : ∀ l < r,f l=0) (trace : T f=0) :
      P=0 := by
    have pref := oldTraceZero pm p0 left trace
    have adv := stage_advance_model pd pm
    have integral (l : Fin (s+1)) (lk : l≤k) (live : b l≠0) :
        (primitive P).eval (nodes A l)=0 := by
      have zero := strict_zero_advance strict (w:=f) (i:=l) (fun a ha=>pref a (ha.trans_le lk))
      have agree : mat A f l=(primitive P).eval (nodes A l) := sub_eq_zero.mp (clean l live _ adv)
      exact agree.symm.trans zero
    exact raw_prefix_three_clock_hermite_zero pd ix jy kz yx zx zy p0
      ((at_live pm i li).symm.trans (pref i (ij.trans jk)))
      ((at_live pm j lj).symm.trans (pref j jk))
      (integral i (ij.trans jk).le li) (integral j jk.le lj) (integral k le_rfl lk)
  have qdeg (c : Fin 5→K) : (Q c).natDegree≤5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n big
    change (∑ m,c m • polys m).coeff n=0
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m _
    rw [smul_eq_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      ((raw_prefix_five_model_properties _ _ _ m).1.trans_lt big),mul_zero]
  have qorigin (c : Fin 5→K) : (Q c).eval 0=0 := by
    change (∑ m,c m • polys m).eval 0=0
    rw [eval_finsetSum]
    apply Finset.sum_eq_zero
    intro m _
    rw [eval_smul,(raw_prefix_five_model_properties _ _ _ m).2,smul_zero]
  have combo (c : Fin 5→K) : V c-evalNodes A (Q c)∈zeroSpace A 5 := by
    change (∑ m,c m • stages m)-evalNodes A (∑ m,c m • polys m)∈zeroSpace A 5
    rw [map_sum,←Finset.sum_sub_distrib]
    apply (zeroSpace A 5).sum_mem
    intro m _
    rw [map_smul,←smul_sub]
    exact (zeroSpace A 5).smul_mem _ (raw_prefix_five_genuine_model gModel m)
  have comboBefore (c : Fin 5→K) (l : Fin (s+1)) (before : l < r) : V c l=0 := by
    change (∑ m,c m • stages m) l=0
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro m _
    change c m • rawPrefixCubicFiveStages A g m l=0
    rw [raw_prefix_five_zero_before strict gEarlier m l before,smul_zero]
  have inj : Function.Injective L := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    have zero : T (V c)=0 := hc
    exact raw_prefix_cubic_five_coefficients_zero en ix c
      (detected (combo c) (qdeg c) (qorigin c) (comboBefore c) zero)
  obtain ⟨c,trace⟩ := (LinearMap.injective_iff_surjective.mp inj) (T w)
  change T (V c)=T w at trace
  have diffTrace : T (V c-w)=0 := by rw [map_sub,trace,sub_self]
  have diffModel : (V c-w)-evalNodes A (Q c)∈zeroSpace A 5 := by
    rw [show (V c-w)-evalNodes A (Q c)=(V c-evalNodes A (Q c))-w from by abel]
    exact (zeroSpace A 5).sub_mem (combo c) pure
  have diffBefore (l : Fin (s+1)) (before : l < r) : (V c-w) l=0 := by
    rw [Pi.sub_apply,comboBefore c l before,wEarlier l before,sub_self]
  have c0 : c=0 := raw_prefix_cubic_five_coefficients_zero en ix c
    (detected diffModel (qdeg c) (qorigin c) diffBefore diffTrace)
  have allTrace : T w=0 := by rw [←trace,c0,map_zero,map_zero]
  funext l
  change w l=0
  by_cases live : b l≠0
  · exact clean l live _ (zeroSpace_mono A (by decide : 5≤6) pure)
  rcases raw l (not_ne_iff.mp live) with h|h|h|h
  · exact wEarlier l h
  · rw [h]; exact congrFun allTrace 0
  · rw [h]; exact congrFun allTrace 1
  · rw [h]; exact congrFun allTrace 2

#print axioms raw_prefix_pure_five_detected_before_marker

end
end RKResearch.Certified.Graded
end
