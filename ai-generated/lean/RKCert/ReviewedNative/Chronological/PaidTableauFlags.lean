module
public import RKCert.ReviewedNative.Chronological.MarkTentBound
public import RKCert.ReviewedNative.ACWordDIRKUniform
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open RKResearch Module FiniteRootedTree Matrix
open scoped FiniteRootedTree Matrix Classical
noncomputable section
variable {K : Type*} [Field K] {n p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}

/-- The actual moment-kernel defect flag, not only the homogeneous
word differences, which cease to exhaust this flag after the midpoint. -/
def paidWordDefect (A : Matrix (Fin n) (Fin n) K) (b : Fin n→K) (p j : ℕ) :
    Submodule K (Fin n→K) :=
  acWordSpace A j ⊓ iInf (fun i : Fin (p-j)=>(probe A b i.val).ker)

theorem mem_paidWordDefect (j : ℕ) (v : Fin n→K) :
    v∈paidWordDefect A b p j↔v∈acWordSpace A j ∧ ∀ k : ℕ,k+j<p→probe A b k v=0 := by
  unfold paidWordDefect
  rw [Submodule.mem_inf,Submodule.mem_iInf]
  constructor
  · rintro ⟨hv,hk⟩
    exact ⟨hv,fun k hp=>hk ⟨k,by omega⟩⟩
  · rintro ⟨hv,hk⟩
    exact ⟨hv,fun i=>hk i.val (by have := i.isLt; omega)⟩

theorem paidWordDefect_mono : Monotone (paidWordDefect A b p) := by
  intro j k hj v hv
  obtain ⟨hm,hp⟩ := (mem_paidWordDefect j v).mp hv
  exact (mem_paidWordDefect k v).mpr ⟨acWordSpace_mono A hj hm,fun l hl=>hp l (by omega)⟩

theorem paidWordDefect_le (j : ℕ) : paidWordDefect A b p j≤acWordSpace A j := inf_le_left

theorem probe_clock_advance (A : Matrix (Fin n) (Fin n) K) (b v : Fin n→K) (k : ℕ) :
    probe A b k ((Matrix.diagonal (nodes A)).mulVecLin v)=probe A b (k+1) v := by
  simp only [probe,row_apply,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,dotProduct,pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem clock_matrix_diag (A : Matrix (Fin n) (Fin n) K) :
    (Matrix.diagonal (nodes A)).mulVecLin=diag (nodes A) := by
  ext v i
  simp [Matrix.mulVec_diagonal]

/-- Primitive adjoint identity on every paid chronological word column. -/
theorem probe_primitive_word (h : HasACWordOrder p A b) (j a : ℕ) (hp : a+j+2≤p)
    (v : Fin n→K) (hv : v∈acWordSpace A j) :
    ((a+1:ℕ):K)*probe A b a (A.mulVecLin v)=probe A b 0 v-probe A b (a+1) v := by
  let L : (Fin n→K)→ₗ[K]K := ((a+1:ℕ):K) • (probe A b a).comp A.mulVecLin-
    probe A b 0+probe A b (a+1)
  have hL : acWordSpace A j≤L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,hj,rfl⟩
    have hf : IsUnit ((t.factorial:ℕ):K) := IsUnit.of_mul_eq_one _ (h t ht (by omega))
    rw [factorial,PNat.mul_coe,Nat.cast_mul] at hf
    have hu := isUnit_of_mul_isUnit_right hf
    apply (LinearMap.mem_ker.mpr)
    apply hu.mul_left_cancel
    rw [mul_zero,← smul_eq_mul,← map_smul]
    change L (normTree A t)=0
    let r := (t.order:ℕ)
    have hr : (r:K)≠0 := (h.hasQuadratureOrder.isUnit (n:=r) t.order.pos (by omega)).ne_zero
    have h₀ := h.probe_normTree (k:=0) ht (by omega)
    have h₁ := h.probe_normTree (k:=a+1) ht (by omega)
    have h₂ := h.probe_normTree (k:=a) (ACWordTree.primitive ht) (by simp only [order,PNat.add_coe,PNat.one_coe]; omega)
    rw [normTree_unary,map_smul,smul_eq_mul,← mul_assoc] at h₂
    change ((0+r:ℕ):K)*probe A b 0 (normTree A t)=1 at h₀
    change ((a+1+r:ℕ):K)*probe A b (a+1) (normTree A t)=1 at h₁
    change ((a+(1+r):ℕ):K)*(r:K)*probe A b a (A.mulVecLin (normTree A t))=1 at h₂
    simp only [Nat.zero_add,Nat.cast_add,Nat.cast_one] at h₀ h₁ h₂
    change (↑(a+1:ℕ):K)*probe A b a (A.mulVecLin (normTree A t))-
      probe A b 0 (normTree A t)+probe A b (a+1) (normTree A t)=0
    have hz : ((a:K)+1+(r:K))≠0 := by
      intro he
      rw [he,zero_mul] at h₁
      exact zero_ne_one h₁
    apply (mul_right_cancel₀ (mul_ne_zero hr hz) : ∀ {x y : K},x*(r* (a+1+r):K)=y*_→x=y)
    rw [zero_mul]
    push_cast
    linear_combination ((a:K)+1)*h₂-((a:K)+1+(r:K))*h₀+(r:K)*h₁
  have hz := LinearMap.mem_ker.mp (hL hv)
  change ((a+1:ℕ):K)*probe A b a (A.mulVecLin v)-probe A b 0 v+probe A b (a+1) v=0 at hz
  linear_combination hz


theorem paidWordDefect_clock (j : ℕ) (v : Fin n→K) (hv : v∈paidWordDefect A b p j) :
    (Matrix.diagonal (nodes A)).mulVecLin v∈paidWordDefect A b p (j+1) := by
  obtain ⟨hm,hp⟩ := (mem_paidWordDefect j v).mp hv
  apply (mem_paidWordDefect (j+1) _).mpr
  refine ⟨?_,?_⟩
  · rw [clock_matrix_diag]
    exact diag_acWordSpace A j hm
  · intro k hk
    rw [probe_clock_advance]
    exact hp (k+1) (by omega)

theorem paidWordDefect_primitive (h : HasACWordOrder p A b) (j : ℕ)
    (v : Fin n→K) (hv : v∈paidWordDefect A b p j) :
    A.mulVecLin v∈paidWordDefect A b p (j+1) := by
  obtain ⟨hm,hp⟩ := (mem_paidWordDefect j v).mp hv
  apply (mem_paidWordDefect (j+1) _).mpr
  refine ⟨mat_acWordSpace A j hm,?_⟩
  intro k hk
  have he := probe_primitive_word h j k (by omega) v hm
  rw [hp 0 (by omega),hp (k+1) (by omega),sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left ((h.hasQuadratureOrder.isUnit (n:=k+1) (by omega) (by omega)).ne_zero)

theorem paidWordDefect_residual (h : HasACWordOrder p A b) (j : ℕ)
    (v : Fin n→K) (hv : v∈acWordSpace A j) :
    ((Matrix.diagonal (nodes A))*A-A*(Matrix.diagonal (nodes A))-A^2).mulVecLin v∈
      paidWordDefect A b p (j+2) := by
  let X := (Matrix.diagonal (nodes A)).mulVecLin
  let B := A.mulVecLin
  have hBv : B v∈acWordSpace A (j+1) := mat_acWordSpace A j hv
  have hXv : X v∈acWordSpace A (j+1) := by
    rw [show X=diag (nodes A) from clock_matrix_diag A]
    exact diag_acWordSpace A j hv
  rw [matrix_residual_linear]
  change X (B v)-B (X v)-B (B v)∈_
  apply (mem_paidWordDefect (j+2) _).mpr
  constructor
  · refine (acWordSpace A (j+2)).sub_mem ((acWordSpace A (j+2)).sub_mem ?_ ?_) ?_
    · rw [show X=diag (nodes A) from clock_matrix_diag A]
      exact diag_acWordSpace A (j+1) hBv
    · exact mat_acWordSpace A (j+1) hXv
    · exact mat_acWordSpace A (j+1) hBv
  · intro a ha
    have h₁ := probe_primitive_word h j (a+1) (by omega) v hv
    have h₂ := probe_primitive_word h (j+1) a (by omega) (X v) hXv
    have h₃ := probe_primitive_word h (j+1) a (by omega) (B v) hBv
    have h₄ := probe_primitive_word h j 0 (by omega) v hv
    change _*probe A b (a+1) (B v)=_ at h₁
    change _*probe A b a (B (X v))=_ at h₂
    change _*probe A b a (B (B v))=_ at h₃
    change _*probe A b 0 (B v)=_ at h₄
    have hclock (k : ℕ) (w : Fin n→K) : probe A b k (X w)=probe A b (k+1) w :=
      probe_clock_advance A b w k
    rw [hclock,hclock] at h₂
    rw [map_sub,map_sub,hclock]
    have hu : ((a+1:ℕ):K)≠0 := (h.hasQuadratureOrder.isUnit (n:=a+1) (by omega) (by omega)).ne_zero
    apply (mul_left_cancel₀ hu : ∀ {x y : K},((a+1:ℕ):K)*x=((a+1:ℕ):K)*y→x=y)
    rw [mul_zero]
    push_cast at h₁ h₂ h₃ h₄ ⊢
    linear_combination h₁-h₂-h₃-h₄


theorem homogeneous_le_paidWordDefect (h : HasACWordOrder p A b) (j : ℕ) :
    acWordZeroSpace A j≤paidWordDefect A b p j := by
  intro v hv
  apply (mem_paidWordDefect j v).mpr
  exact ⟨acWordMidpoint_le_wordSpace A (q:=j) le_rfl (Submodule.mem_sup_right hv),
    fun k hk=>h.zeroSpace_le_probe_ker (by omega) hv⟩

theorem paidWordCoeff_le (j q : ℕ) (h : q≤j) :
    (coeffEval A q).range≤acWordSpace A j :=
  le_sup_left.trans (acWordMidpoint_le_wordSpace A h)

theorem paidWordSpace_coeff_sup (h : HasACWordOrder p A b) (j : ℕ) (hp : j<p) :
    acWordSpace A j=(coeffEval A j).range⊔paidWordDefect A b p j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,hj,rfl⟩
    let k := (t.order:ℕ)-1
    have hgrade : (t.order:ℕ)=k+1 := by have := t.order.pos; omega
    have hk : k≤j := by omega
    have hscale : IsUnit ((t.forestFactorial:ℕ):K) := by
      have hf := IsUnit.of_mul_eq_one _ (h t ht (by omega))
      rw [factorial,PNat.mul_coe,Nat.cast_mul] at hf
      exact isUnit_of_mul_isUnit_right hf
    apply ((coeffEval A j).range⊔paidWordDefect A b p j).smul_mem_iff_of_isUnit hscale |>.mp
    change normTree A t∈_
    have hz := homogeneous_le_paidWordDefect h j (normTree_sub_clockTree_mem_acWordZeroSpace A ht hgrade hj)
    have he : normTree A (clockTree k)∈(coeffEval A j).range := by
      refine ⟨Pi.single ⟨k,by omega⟩ 1,?_⟩
      rw [coeffEval_single]
    exact Submodule.mem_sup.mpr ⟨_,he,_,hz,by abel⟩
  · exact sup_le (paidWordCoeff_le j j le_rfl) (paidWordDefect_le j)

def paidWordMoment (A : Matrix (Fin n) (Fin n) K) (b : Fin n→K) (p j : ℕ) :
    (Fin n→K)→ₗ[K](Fin (p-j)→K) := LinearMap.pi (fun i=>probe A b i.val)

theorem paidWordDefect_eq_inf_ker (j : ℕ) :
    paidWordDefect A b p j=acWordSpace A j⊓(paidWordMoment A b p j).ker := by
  ext v
  rw [mem_paidWordDefect]
  constructor
  · rintro ⟨hv,h⟩
    refine ⟨hv,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact h i.val (by have := i.isLt; omega)
  · rintro ⟨hv,h⟩
    refine ⟨hv,fun k hk=>?_⟩
    exact congrFun (LinearMap.mem_ker.mp h) ⟨k,by omega⟩

theorem paidWordCoeff_separated (h : HasACWordOrder p A b) (q j : ℕ)
    (hq : 2*q+1≤p) (hj : q+j+1≤p) (a : Fin (q+1)→K)
    (ha : coeffEval A q a∈paidWordDefect A b p j) : a=0 := by
  apply coeff_separated_of_quadrature_probes h.hasQuadratureOrder hq _ a ha
  intro i v hv
  exact (mem_paidWordDefect j v).mp hv |>.2 i.val (by have := i.isLt; omega)

/-- The actual visible dimension is precisely the smaller of the
word degree budget and the remaining moment budget. -/
theorem paidWord_visible_dimension (h : HasACWordOrder p A b) (j : ℕ) (hj : j<p) :
    finrank K (acWordSpace A j)-finrank K (paidWordDefect A b p j)=min (j+1) (p-j) := by
  have hr := image_rank_nullity (paidWordMoment A b p j) (acWordSpace A j)
  rw [← paidWordDefect_eq_inf_ker] at hr
  have hd := Submodule.finrank_mono (show (acWordSpace A j).map (paidWordMoment A b p j)≤⊤ from le_top)
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hv := paidWordSpace_coeff_sup h j hj
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (coeffEval A j).range (paidWordDefect A b p j)
  rw [← hv] at hdim
  have hco := LinearMap.finrank_range_le (coeffEval A j)
  rw [Module.finrank_fin_fun] at hco
  let m := min (j+1) (p-j)
  have hm : 0<m := by dsimp [m]; omega
  let q := m-1
  have hq : q≤j := by dsimp [q,m]; omega
  have hq' : q+1=m := by dsimp [q]; omega
  have hsep : ∀ a,coeffEval A q a∈paidWordDefect A b p j→a=0 := by
    intro a ha
    exact paidWordCoeff_separated h q j (by dsimp [q,m]; omega) (by dsimp [q,m]; omega) a ha
  have hdim' := finrank_range_sup_eq_of_separation (coeffEval A q) (paidWordDefect A b p j) hsep
  have he := Submodule.finrank_mono (sup_le (paidWordCoeff_le j q hq) (paidWordDefect_le (A:=A) (b:=b) (p:=p) j))
  rw [hdim',hq'] at he
  change _=m
  have hm₁ : m≤j+1 := min_le_left _ _
  have hm₂ : m≤p-j := min_le_right _ _
  dsimp only [m] at he ⊢
  omega


theorem paidWord_clockTree (k : ℕ) : ACWordTree (clockTree k) := by
  have h (t : FiniteRootedTree) (ht : ACWordTree t) (l : ℕ) : ACWordTree (t.addBush l) := by
    induction l with
    | zero => simpa only [addBush] using ht
    | succ l ih => simpa only [addBush] using ACWordTree.clock ih
  simpa only [clockTree,bushyTree,Nat.natPred_succPNat] using h .leaf ACWordTree.leaf k

theorem probe_primitive_coeffEval (h : HasACWordOrder p A b) (q k : ℕ)
    (hp : k+q+2≤p) (a : Fin (q+1)→K) :
    probe A b k (A.mulVecLin (coeffEval A q a))=
      ∑ i : Fin (q+1),(a i/((i.val+1:ℕ):K))/((k+i.val+2:ℕ):K) := by
  rw [coeffEval_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have he := h.probe_normTree (k:=k) (ACWordTree.primitive (paidWord_clockTree i.val))
    (by simp only [order,PNat.add_coe,PNat.one_coe,order_clockTree]; omega)
  rw [normTree_unary,map_smul,smul_eq_mul,order_clockTree] at he
  simp only [order,PNat.add_coe,PNat.one_coe,order_clockTree] at he
  rw [show k+(1+(i.val+1))=k+i.val+2 by omega] at he
  have hu₁ := (h.hasQuadratureOrder.isUnit (n:=i.val+1) (by omega) (by omega)).ne_zero
  have hu₂ := (h.hasQuadratureOrder.isUnit (n:=k+i.val+2) (by omega) (by omega)).ne_zero
  rw [map_smul,map_smul,smul_eq_mul]
  apply (eq_div_iff hu₂).mpr
  apply (eq_div_iff hu₁).mpr
  rw [show a i*probe A b k (A.mulVecLin (normTree A (clockTree i.val))) * ↑(k+i.val+2:ℕ)*↑(i.val+1:ℕ)=
    a i*(↑(k+i.val+2:ℕ)*(↑(i.val+1:ℕ)*probe A b k (A.mulVecLin (normTree A (clockTree i.val))))) by ring,he,mul_one]

/-- Shifted Cauchy separation for the primitive, without a positivity
argument and valid in every factorial-admissible field. -/
theorem paidWord_primitive_separated (h : HasACWordOrder p A b) (q j : ℕ)
    (hq : 2*q+2≤p) (hj : q+j+2≤p) (a : Fin (q+1)→K)
    (ha : A.mulVecLin (coeffEval A q a)∈paidWordDefect A b p (j+1)) : a=0 := by
  let c : Fin (q+1)→K := fun i=>a i/((i.val+1:ℕ):K)
  have hc := moments_detect_of_units (fun l hl hp=>(h.hasQuadratureOrder.isUnit (n:=l) hl hp).ne_zero)
     (d:=2) (by decide) (by omega : q+1≤p+1) (fun i l=>by have := i.isLt; have := l.isLt; omega)
      c (by
        intro i
        have hz := (mem_paidWordDefect (j+1) _).mp ha |>.2 i.val (by have := i.isLt; omega)
        rw [probe_primitive_coeffEval h q i.val (by have := i.isLt; omega) a] at hz
        exact hz)
  funext i
  have hz := hc i
  change a i/((i.val+1:ℕ):K)=0 at hz
  exact (div_eq_zero_iff.mp hz).resolve_right ((h.hasQuadratureOrder.isUnit (n:=i.val+1) (by omega) (by have := i.isLt; omega)).ne_zero)

theorem paidWord_inclusion_excess (h : HasACWordOrder p A b) (j : ℕ) (hj : j+1<p) :
    finrank K (acWordSpace A j⊓paidWordDefect A b p (j+1) : Submodule K (Fin n→K))≤
      finrank K (paidWordDefect A b p j)+(min (j+1) (p-j)-min (j+2) (p-(j+1))) := by
  let m := min (j+1) (p-j)
  let m' := min (j+2) (p-(j+1))
  let q := min m m'-1
  let H := acWordSpace A j⊓paidWordDefect A b p (j+1)
  have hq : q≤j := by dsimp [q,m,m']; omega
  have hqpos : q+1=min m m' := by dsimp [q,m,m']; omega
  have hsep (a : Fin (q+1)→K) (ha : coeffEval A q a∈H) : a=0 :=
    paidWordCoeff_separated h q (j+1) (by dsimp [q,m,m']; omega) (by dsimp [q,m,m']; omega) a ha.2
  have hsum := finrank_range_sup_eq_of_separation (coeffEval A q) H hsep
  have hdim := Submodule.finrank_mono (sup_le (paidWordCoeff_le j q hq) (show H≤acWordSpace A j from inf_le_left))
  rw [hsum,hqpos] at hdim
  have hr := paidWord_visible_dimension h j (by omega)
  have hm := Submodule.finrank_mono (paidWordDefect_le (A:=A) (b:=b) (p:=p) j)
  change finrank K H≤finrank K (paidWordDefect A b p j)+(m-m')
  change finrank K (acWordSpace A j)-finrank K (paidWordDefect A b p j)=m at hr
  omega

theorem paidWord_primitive_excess (h : HasACWordOrder p A b) (j : ℕ) (hj : j+1<p) :
    finrank K (acWordSpace A j⊓(paidWordDefect A b p (j+1)).comap A.mulVecLin : Submodule K (Fin n→K))≤
      finrank K (paidWordDefect A b p j)+(min (j+1) (p-j)-min (j+2) (p-(j+1))) := by
  let m := min (j+1) (p-j)
  let m' := min (j+2) (p-(j+1))
  let q := min m m'-1
  let H := acWordSpace A j⊓(paidWordDefect A b p (j+1)).comap A.mulVecLin
  have hq : q≤j := by dsimp [q,m,m']; omega
  have hqpos : q+1=min m m' := by dsimp [q,m,m']; omega
  have hsep (a : Fin (q+1)→K) (ha : coeffEval A q a∈H) : a=0 :=
    paidWord_primitive_separated h q j (by dsimp [q,m,m']; omega) (by dsimp [q,m,m']; omega) a ha.2
  have hsum := finrank_range_sup_eq_of_separation (coeffEval A q) H hsep
  have hdim := Submodule.finrank_mono (sup_le (paidWordCoeff_le j q hq) (show H≤acWordSpace A j from inf_le_left))
  rw [hsum,hqpos] at hdim
  have hr := paidWord_visible_dimension h j (by omega)
  have hm := Submodule.finrank_mono (paidWordDefect_le (A:=A) (b:=b) (p:=p) j)
  change finrank K H≤finrank K (paidWordDefect A b p j)+(m-m')
  change finrank K (acWordSpace A j)-finrank K (paidWordDefect A b p j)=m at hr
  omega


theorem paidWord_active_card (h : HasACWordOrder p A b) (j : ℕ) (hj : j<p) :
    (activePositions (paidWordDefect A b p j) (acWordSpace A j)).card=min (j+1) (p-j) := by
  rw [activePositions_card _ _ (paidWordDefect_le j),paidWord_visible_dimension h j hj]

/-- The actual tableau supplies the section rank premise of the
weak run-rate theorem; the imbalance is the physical pivot count,
not an abstract substitute. -/
theorem paidWord_section_rank_bound (h : HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (j a c : ℕ) (hj : j+1<p) (hac : a≤c) :
    finrank K (sectionSpace (acWordSpace A j) a c)-
      finrank K (sectionSpace (paidWordDefect A b p j) a c)≤
      quotientImageRank (intervalMatrix a c A).mulVecLin (sectionSpace (acWordSpace A j) a c)
        (sectionSpace (paidWordDefect A b p (j+1)) a c)+
        markImbalance (paidWordDefect A b p) (acWordSpace A) j c := by
  have he := section_rank_mark_bound A hA (paidWordDefect A b p j) (acWordSpace A j)
    (paidWordDefect A b p (j+1)) (acWordSpace A (j+1)) (paidWordDefect_le j) (paidWordDefect_le (j+1))
    (paidWordDefect_primitive h j) (fun z hz=>mat_acWordSpace A j hz) _
    (paidWord_primitive_excess h j hj) a c hac
  unfold markImbalance
  rw [paidWord_active_card h j (by omega),paidWord_active_card h (j+1) hj]
  exact he

theorem paidWord_markImbalance_bounds (h : HasACWordOrder p A b)
    (j a : ℕ) (hj : j+1<p) :
    markImbalance (paidWordDefect A b p) (acWordSpace A) j a≤
      1+min ((birthPositions (paidWordDefect A b p) j).filter (fun i=>i.val < a)).card
        ((birthPositions (acWordSpace A) j).filter (fun i=>a≤ i.val)).card := by
  apply markImbalance_bounds (paidWordDefect A b p) (acWordSpace A) paidWordDefect_mono
    (fun _ _ h=>acWordSpace_mono A h) paidWordDefect_le j a
  · rw [paidWord_active_card h j (by omega),paidWord_active_card h (j+1) hj]
    exact paidWord_inclusion_excess h j hj
  · rw [paidWord_active_card h j (by omega),paidWord_active_card h (j+1) hj]
    omega
  · rw [paidWord_active_card h j (by omega),paidWord_active_card h (j+1) hj]
    omega

theorem paidWord_markImbalance_lipschitz (h : HasACWordOrder p A b)
    (j a c : ℕ) (hj : j+1<p) (hac : a≤c) :
    let M := ((birthPositions (paidWordDefect A b p) j).filter (fun i=>a≤ i.val ∧ i.val < c)).card+
      ((birthPositions (acWordSpace A) j).filter (fun i=>a≤ i.val ∧ i.val < c)).card
    markImbalance (paidWordDefect A b p) (acWordSpace A) j a≤markImbalance (paidWordDefect A b p) (acWordSpace A) j c+M ∧
      markImbalance (paidWordDefect A b p) (acWordSpace A) j c≤markImbalance (paidWordDefect A b p) (acWordSpace A) j a+M := by
  apply markImbalance_interval_lipschitz _ _ paidWordDefect_mono (fun _ _ h=>acWordSpace_mono A h) paidWordDefect_le j a c hac
  rw [paidWord_active_card h j (by omega),paidWord_active_card h (j+1) hj]
  exact paidWord_inclusion_excess h j hj

end
end RKResearch.Certified.Graded.Chronological
