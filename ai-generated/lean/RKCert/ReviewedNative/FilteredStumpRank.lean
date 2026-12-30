module
public import RKCert.ReviewedNative.FilteredStump
public import RKCert.OperatorFiltration
public import RKCert.NearOrder.Support
public import RKCert.ReviewedNative.GradedDefects
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
namespace RKResearch.Certified.FilteredStump
open RKResearch FiniteRootedTree FilteredShift TreeStumpMinimal PrescribedTreeStump
open Module
open scoped FiniteRootedTree Classical
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B] [FiniteDimensional K B]

/-- Functionals obtained by filling a single hole at a cost of at most j vertices. -/
def stumpSpace (D : B→ₗ[K] B) (out : B→ₗ[K] K) (j : ℕ) :
    Submodule K (B→ₗ[K] K) :=
  Submodule.span K {f | ∃ C : Stump, stumpCost C ≤ j ∧ f = algebraRead D out C}

theorem read_mem_stumpSpace (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (C : Stump) {j : ℕ} (h : stumpCost C ≤ j) :
    algebraRead D out C ∈ stumpSpace D out j :=
  Submodule.subset_span ⟨C,h,rfl⟩

theorem stumpSpace_mono (D : B→ₗ[K] B) (out : B→ₗ[K] K) {j k : ℕ}
    (h : j≤k) : stumpSpace D out j≤stumpSpace D out k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,rfl⟩
  exact read_mem_stumpSpace D out C (hC.trans h)

theorem dual_stumpSpace (D : B→ₗ[K] B) (out : B→ₗ[K] K) (j : ℕ) :
    stumpSpace D out j≤(stumpSpace D out (j+1)).comap D.dualMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,rfl⟩
  exact read_mem_stumpSpace D out (.extension C) (by change stumpCost C+1≤j+1; omega)

/-- The two primitive one-vertex operations on stump functionals. -/
def paidStumpOperators (D : B→ₗ[K] B) : Set (Module.End K (B→ₗ[K] K)) :=
  {D.dualMap,(LinearMap.mulLeft K (D 1)).dualMap}

theorem clock_dual_stumpSpace (D : B→ₗ[K] B) (out : B→ₗ[K] K) (j : ℕ) :
    stumpSpace D out j≤(stumpSpace D out (j+1)).comap (LinearMap.mulLeft K (D 1)).dualMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,rfl⟩
  have h := read_mem_stumpSpace D out (.rootedSum C (.leaf ◂ .leaf)) (j:=j+1)
    (by change stumpCost C+(2-1)≤j+1; omega)
  change (algebraRead D out C).comp (LinearMap.mulLeft K (D 1)) ∈ stumpSpace D out (j+1)
  simpa only [algebraRead,algebraWeight,one_mul] using h

theorem paidStumpOperators_step (D : B→ₗ[K] B) (out : B→ₗ[K] K) (j : ℕ)
    (E : Module.End K (B→ₗ[K] K)) (he : E∈paidStumpOperators D) :
    stumpSpace D out j≤(stumpSpace D out (j+1)).comap E := by
  simp only [paidStumpOperators,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl|rfl
  · exact dual_stumpSpace D out j
  · exact clock_dual_stumpSpace D out j

/-- Allow all single-hole multiplications whose tree costs at most d
vertices, rather than only multiplication by the abscissae. -/
def boundedStumpOperators (D : B→ₗ[K] B) (d : ℕ) : Set (Module.End K (B→ₗ[K] K)) :=
  {E | E=D.dualMap ∨ ∃ t : FiniteRootedTree, t.order.val≤d+1 ∧
    E=(LinearMap.mulLeft K (algebraWeight D t)).dualMap}

theorem boundedStumpOperators_step (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (d : ℕ) (hd : 0<d) (j : ℕ)
    (E : Module.End K (B→ₗ[K] K)) (he : E∈boundedStumpOperators D d) :
    stumpSpace D out j≤(stumpSpace D out (j+d)).comap E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,rfl⟩
  rcases he with rfl|⟨t,ht,rfl⟩
  · change (algebraRead D out C).comp D ∈ stumpSpace D out (j+d)
    exact read_mem_stumpSpace D out (.extension C) (by change stumpCost C+1≤j+d; omega)
  · change (algebraRead D out C).comp (LinearMap.mulLeft K (algebraWeight D t)) ∈ stumpSpace D out (j+d)
    exact read_mem_stumpSpace D out (.rootedSum C t)
      (by change stumpCost C+(t.order.val-1)≤j+d; omega)

theorem stumpSpace_rank_growth_stride (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (d : ℕ) (hd : 0<d) (j k : ℕ) :
    min (finrank K (RKCert.LinearFiltration.operatorHull (boundedStumpOperators D d) (stumpSpace D out j)))
      (finrank K (stumpSpace D out j)+k)≤finrank K (stumpSpace D out (j+k*d)) :=
  RKCert.LinearFiltration.rank_growth_stride _ _ (fun _ _ h=>stumpSpace_mono D out h)
    d (boundedStumpOperators_step D out d hd) j k

theorem stumpSpace_operatorHull_top_of_cyclic (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (hcyc : LinearIndependent K (fun i : Fin (finrank K B) =>
      ((D.dualMap : Module.End K (B→ₗ[K] K))^i.val) out))
    (j : ℕ) :
    RKCert.LinearFiltration.operatorHull (paidStumpOperators D) (stumpSpace D out j)=⊤ := by
  apply RKCert.LinearFiltration.operatorHull_eq_top_of_independent_powers
    (paidStumpOperators D) (stumpSpace D out j) (D:=D.dualMap) (v:=out)
    (by simp [paidStumpOperators]) (read_mem_stumpSpace D out .hole (Nat.zero_le j))
    (finrank K B) (by simp) hcyc

/-- If the linear output is cyclic for the transpose operator, the stump
filtration cannot plateau before it fills the dual. -/
theorem stumpSpace_strict_of_cyclic (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (hcyc : LinearIndependent K (fun i : Fin (finrank K B) =>
      ((D.dualMap : Module.End K (B→ₗ[K] K))^i.val) out))
    (j : ℕ) (hproper : stumpSpace D out j≠⊤) :
    stumpSpace D out j < stumpSpace D out (j+1) :=
  RKCert.LinearFiltration.strict_of_hull_top _ _ (fun _ _ h=>stumpSpace_mono D out h)
    (paidStumpOperators_step D out) j (stumpSpace_operatorHull_top_of_cyclic D out hcyc j) hproper

/-- Growth up to the initial two-operator hull, even when the output is
not cyclic for D alone. -/
theorem stumpSpace_rank_growth_hull (D : B→ₗ[K] B) (out : B→ₗ[K] K) (j k : ℕ) :
    min (finrank K (RKCert.LinearFiltration.operatorHull (paidStumpOperators D) (stumpSpace D out j)))
      (finrank K (stumpSpace D out j)+k)≤finrank K (stumpSpace D out (j+k)) :=
  RKCert.LinearFiltration.rank_growth _ _ (fun _ _ h=>stumpSpace_mono D out h) (paidStumpOperators_step D out) j k

/-- Every vertex of additional stump cost contributes at least one more
observable dimension until the entire dual has been reached. -/
theorem stumpSpace_rank_growth_cyclic (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (hcyc : LinearIndependent K (fun i : Fin (finrank K B) =>
      ((D.dualMap : Module.End K (B→ₗ[K] K))^i.val) out))
    (j k : ℕ) :
    min (finrank K B) (finrank K (stumpSpace D out j)+k) ≤
      finrank K (stumpSpace D out (j+k)) := by
  have h := RKCert.LinearFiltration.rank_growth_of_hull_top (paidStumpOperators D) (stumpSpace D out)
    (fun _ _ h=>stumpSpace_mono D out h) (paidStumpOperators_step D out) j k
    (stumpSpace_operatorHull_top_of_cyclic D out hcyc j)
  simpa using h

/-- All normalized equal-order trees have the same scalar profile, even
after inserting them into a fixed stump. This is a natural-number identity. -/
theorem forestFactorial_plug_cross (C : Stump) (t u : FiniteRootedTree)
    (h : t.order = u.order) :
    (C.plug t).forestFactorial * u.forestFactorial =
      (C.plug u).forestFactorial * t.forestFactorial := by
  induction C generalizing t u with
  | hole => exact mul_comm _ _
  | extension C ih =>
    have h' : (.leaf ◂ t : FiniteRootedTree).order=(.leaf ◂ u : FiniteRootedTree).order := by
      simp only [order,h]
    have e := ih (.leaf ◂ t) (.leaf ◂ u) h'
    simp only [forestFactorial,one_mul,h] at e
    simp only [Stump.plug]
    have e' : u.order * ((C.plug (.leaf ◂ t)).forestFactorial * u.forestFactorial) =
        u.order * ((C.plug (.leaf ◂ u)).forestFactorial * t.forestFactorial) := by
      calc
        _ = (C.plug (.leaf ◂ t)).forestFactorial * (u.order * u.forestFactorial) := by ac_rfl
        _ = (C.plug (.leaf ◂ u)).forestFactorial * (u.order * t.forestFactorial) := e
        _ = _ := by ac_rfl
    exact mul_left_cancel e'
  | rootedSum C w ih =>
    have h' : (w#t).order=(w#u).order := by rw [order_rootedSum,order_rootedSum,h]
    have e := ih (w#t) (w#u) h'
    simp only [forestFactorial_rootedSum] at e
    simp only [Stump.plug]
    have e' : w.forestFactorial * ((C.plug (w#t)).forestFactorial * u.forestFactorial) =
        w.forestFactorial * ((C.plug (w#u)).forestFactorial * t.forestFactorial) := by
      calc
        _ = (C.plug (w#t)).forestFactorial * (w.forestFactorial * u.forestFactorial) := by ac_rfl
        _ = (C.plug (w#u)).forestFactorial * (w.forestFactorial * t.forestFactorial) := e
        _ = _ := by ac_rfl
    exact mul_left_cancel e'

theorem factorial_plug_cross (C : Stump) (t u : FiniteRootedTree)
    (h : t.order = u.order) :
    (C.plug t).factorial * u.forestFactorial =
      (C.plug u).factorial * t.forestFactorial := by
  have ho : (C.plug t).order=(C.plug u).order := by
    apply PNat.eq
    rw [order_plug,order_plug,h]
  simp only [factorial,ho,mul_assoc,forestFactorial_plug_cross C t u h]

/-- The span of normalized same-order differences through grade j. -/
def homogeneousDefects (D : B→ₗ[K] B) (j : ℕ) : Submodule K B :=
  Submodule.span K {v | ∃ t u : FiniteRootedTree,
    t.order=u.order ∧ t.order.val≤j+1 ∧
    v=(t.forestFactorial:K) • algebraWeight D t -
      (u.forestFactorial:K) • algebraWeight D u}

/-- All paid stump functionals annihilate all normalized same-order differences.
The order equations are used only after the stump cost is accounted for. -/
theorem homogeneousDefects_le_coannihilator
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {p j k : ℕ}
    (ho : ∀ t : FiniteRootedTree, t.order.val≤p →
      (t.factorial:K)*out (algebraWeight D t)=1)
    (hpay : j+k+1≤p) :
    homogeneousDefects D j ≤ (stumpSpace D out k).dualCoannihilator := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,htu,ht,rfl⟩
  let v : B := (t.forestFactorial:K) • algebraWeight D t -
      (u.forestFactorial:K) • algebraWeight D u
  change v ∈ (stumpSpace D out k).dualCoannihilator
  apply (Submodule.mem_dualCoannihilator v).mpr
  intro f hf
  have hs : stumpSpace D out k ≤ (Module.Dual.eval K B v).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,hC,rfl⟩
    apply LinearMap.mem_ker.mpr
    change algebraRead D out C v=0
    simp only [v,map_sub,map_smul,smul_eq_mul,algebraRead_weight]
    have h1 := ho (C.plug t) (by rw [order_plug];omega)
    have h2 := ho (C.plug u) (by rw [order_plug,←htu];omega)
    have hcross := congrArg (fun n : ℕ+ => (n:K)) (factorial_plug_cross C t u htu)
    simp only [PNat.mul_coe,Nat.cast_mul] at hcross
    have ha : ((C.plug t).factorial:K)≠0 := by
      intro hz; rw [hz,zero_mul] at h1; exact zero_ne_one h1
    have hb : ((C.plug u).factorial:K)≠0 := by
      intro hz; rw [hz,zero_mul] at h2; exact zero_ne_one h2
    apply (mul_eq_zero.mp (?_ : (((C.plug t).factorial:K)*((C.plug u).factorial:K)) *
      ((t.forestFactorial:K)*out (algebraWeight D (C.plug t)) -
       (u.forestFactorial:K)*out (algebraWeight D (C.plug u)))=0)).resolve_left (mul_ne_zero ha hb)
    calc
      _ = ((C.plug u).factorial:K)*(t.forestFactorial:K)*(((C.plug t).factorial:K)*out (algebraWeight D (C.plug t))) -
          ((C.plug t).factorial:K)*(u.forestFactorial:K)*(((C.plug u).factorial:K)*out (algebraWeight D (C.plug u))) := by ring
      _ = 0 := by rw [h1,h2,hcross]; ring
  exact LinearMap.mem_ker.mp (hs hf)

/-- Joint row and defect rank budget, without cyclicity or triangularity. -/
theorem homogeneousDefects_rank_bound
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {p j k : ℕ}
    (ho : ∀ t : FiniteRootedTree, t.order.val≤p →
      (t.factorial:K)*out (algebraWeight D t)=1)
    (hpay : j+k+1≤p) :
    finrank K (homogeneousDefects D j) + finrank K (stumpSpace D out k) ≤ finrank K B := by
  have h := Submodule.finrank_mono (homogeneousDefects_le_coannihilator D out ho hpay)
  calc
    _ ≤ finrank K (stumpSpace D out k).dualCoannihilator + finrank K (stumpSpace D out k) := Nat.add_le_add_right h _
    _ = finrank K B := by rw [Nat.add_comm,Subspace.finrank_add_finrank_dualCoannihilator_eq]

/-- Joint rank budget with the rank of the initial operator hull, even
for noncyclic output and a proper invariant hull. -/
theorem homogeneousDefects_operatorHull_rank_budget
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {p j k : ℕ}
    (ho : ∀ t : FiniteRootedTree, t.order.val≤p →
      (t.factorial:K)*out (algebraWeight D t)=1)
    (hpay : j+k+1≤p) :
    finrank K (homogeneousDefects D j) +
      min (finrank K (RKCert.LinearFiltration.operatorHull (paidStumpOperators D) (stumpSpace D out k)))
        (finrank K (stumpSpace D out k)+(p-j-1-k)) ≤ finrank K B := by
  have h := stumpSpace_rank_growth_hull D out k (p-j-1-k)
  rw [show k+(p-j-1-k)=p-j-1 by omega] at h
  have hb := homogeneousDefects_rank_bound D out ho (j:=j) (k:=p-j-1) (by omega)
  exact (Nat.add_le_add_left h _).trans hb

/-- A larger primitive family can buy rank at a slower rate. Even if
the one-vertex operators have a proper invariant hull, these long
stumps can force additional independent dimensions. -/
theorem homogeneousDefects_stride_rank_budget
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {p j k d n : ℕ}
    (ho : ∀ t : FiniteRootedTree, t.order.val≤p →
      (t.factorial:K)*out (algebraWeight D t)=1)
    (hd : 0<d) (hpay : j+k+n*d+1≤p) :
    finrank K (homogeneousDefects D j) +
      min (finrank K (RKCert.LinearFiltration.operatorHull (boundedStumpOperators D d) (stumpSpace D out k)))
        (finrank K (stumpSpace D out k)+n) ≤ finrank K B := by
  have h := stumpSpace_rank_growth_stride D out d hd k n
  have hb := homogeneousDefects_rank_bound D out ho (j:=j) (k:=k+n*d) (by omega)
  exact (Nat.add_le_add_left h _).trans hb

/-- When the two-operator hull is full, sufficiently many stump rows force
all same-order stage relations, not merely C(q). -/
theorem homogeneousDefects_zero_of_operatorHull_rank
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {p j k : ℕ}
    (ho : ∀ t : FiniteRootedTree, t.order.val≤p →
      (t.factorial:K)*out (algebraWeight D t)=1)
    (hhull : RKCert.LinearFiltration.operatorHull (paidStumpOperators D) (stumpSpace D out k)=⊤)
    (hpay : j+k+1≤p)
    (hr : finrank K B≤finrank K (stumpSpace D out k)+(p-j-1-k)) :
    homogeneousDefects D j=⊥ := by
  have hb := homogeneousDefects_operatorHull_rank_budget D out ho (j:=j) (k:=k) hpay
  rw [hhull,finrank_top,Subspace.dual_finrank_eq,min_eq_left hr] at hb
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Cyclic observation and sufficient row rank force all same-order stage
relations through the selected grade, not just one simplifying assumption. -/
theorem homogeneousDefects_zero_of_cyclic_rank
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {p j k : ℕ}
    (ho : ∀ t : FiniteRootedTree, t.order.val≤p →
      (t.factorial:K)*out (algebraWeight D t)=1)
    (hcyc : LinearIndependent K (fun i : Fin (finrank K B) =>
      ((D.dualMap : Module.End K (B→ₗ[K] K))^i.val) out))
    (hpay : j+k+1≤p)
    (hr : finrank K B≤finrank K (stumpSpace D out k)+(p-j-1-k)) :
    homogeneousDefects D j=⊥ :=
  homogeneousDefects_zero_of_operatorHull_rank D out ho
    (stumpSpace_operatorHull_top_of_cyclic D out hcyc k) hpay hr

/-- If even one normalized defect is nonzero, all the remaining cyclic
growth consumes dimensions that are unavailable to the defect space. -/
theorem cyclic_rank_budget_of_defect
    (D : B→ₗ[K] B) (out : B→ₗ[K] K) {p j k : ℕ}
    (ho : ∀ t : FiniteRootedTree, t.order.val≤p →
      (t.factorial:K)*out (algebraWeight D t)=1)
    (hcyc : LinearIndependent K (fun i : Fin (finrank K B) =>
      ((D.dualMap : Module.End K (B→ₗ[K] K))^i.val) out))
    (hpay : j+k+1≤p) (hne : homogeneousDefects D j ≠ ⊥) :
    finrank K (homogeneousDefects D j) + finrank K (stumpSpace D out k) +
      (p-j-1-k) ≤ finrank K B := by
  have hpos : 0<finrank K (homogeneousDefects D j) := by
    by_contra! hz
    exact hne (Submodule.finrank_eq_zero.mp (by omega))
  have h := stumpSpace_rank_growth_cyclic D out hcyc k (p-j-1-k)
  rw [show k+(p-j-1-k)=p-j-1 by omega] at h
  have hb := homogeneousDefects_rank_bound D out ho (j:=j) (k:=p-j-1) (by omega)
  omega

/-- Nilpotency and a nonzero top chain imply cyclicity of the output.
No choice of coordinate basis or nonzero individual output weights is needed. -/
theorem dual_pow_pair (D : B→ₗ[K] B) (out : B→ₗ[K] K) (n : ℕ) (v : B) :
    (((D.dualMap : Module.End K (B→ₗ[K] K))^n) out) v = out ((D^n) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
    change (((D.dualMap : Module.End K (B→ₗ[K] K))^n) out) (D v) = _
    rw [ih,pow_succ,Module.End.mul_eq_comp,LinearMap.comp_apply]

theorem dual_cyclic_of_top_chain (D : B→ₗ[K] B) (out : B→ₗ[K] K) (v : B)
    (hnil : D^(finrank K B)=0)
    (htop : out ((D^(finrank K B-1)) v) ≠ 0) :
    LinearIndependent K (fun i : Fin (finrank K B) =>
      ((D.dualMap : Module.End K (B→ₗ[K] K))^i.val) out) := by
  let d := finrank K B
  let x : Fin d→(B→ₗ[K] K) := fun i=>((D.dualMap : Module.End K (B→ₗ[K] K))^i.val) out
  let F : (B→ₗ[K] K)→ₗ[K](Fin d→K) :=
    {toFun:=fun f i=>f ((D^(d-1-i.val)) v)
     map_add':=by intro f g; rfl
     map_smul':=by intro a f; rfl}
  let M : Matrix (Fin d) (Fin d) K := Matrix.of (fun i j=>F (x j) i)
  have he (i j : Fin d) : M i j=out ((D^(j.val+(d-1-i.val))) v) := by
    change (((D.dualMap : Module.End K (B→ₗ[K] K))^j.val) out) ((D^(d-1-i.val)) v)=_
    rw [dual_pow_pair,pow_add,Module.End.mul_eq_comp,LinearMap.comp_apply]
  have ht : M.IsLowerTriangular := by
    intro i j hij
    rw [he]
    have h : d≤j.val+(d-1-i.val) := by
      have h₁:=i.isLt; have h₂:=j.isLt
      change i.val<j.val at hij
      omega
    have hz : D^(j.val+(d-1-i.val))=0 := by
      rw [show j.val+(d-1-i.val)=d+(j.val+(d-1-i.val)-d) by omega,pow_add]
      change D^(finrank K B)*_=0
      rw [hnil,zero_mul]
    rw [hz,LinearMap.zero_apply,map_zero]
  have hdiag (i : Fin d) : M i i ≠ 0 := by
    rw [he,show i.val+(d-1-i.val)=d-1 by have:=i.isLt; omega]
    exact htop
  have hd : M.det≠0 := by
    rw [Matrix.det_of_lowerTriangular M ht]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>hdiag i)
  have hi : LinearIndependent K (F ∘ x) := Matrix.linearIndependent_cols_of_det_ne_zero hd
  exact LinearIndependent.of_comp F hi

section Tableau
variable {ι : Type*} [Fintype ι]

/-- The abstract space is exactly the existing native graded defect
space on a tableau, so previous stage-defect lemmas apply unchanged. -/
theorem homogeneousDefects_matrix_eq (A : Matrix ι ι K) (j : ℕ) :
    homogeneousDefects (Graded.mat A) j = Graded.zeroSpace A j := by
  unfold homogeneousDefects Graded.zeroSpace
  congr 1
  ext v
  simp only [Set.mem_setOf_eq,Graded.normTree,algebraWeight_matrix]

/-- Joint rank budget stated directly in terms of a Runge–Kutta tableau. -/
theorem tableau_homogeneousDefects_rank_bound
    {A : Matrix ι ι K} {b : ι→K} {p j k : ℕ}
    (ho : HasOrder p A b) (hpay : j+k+1≤p) :
    finrank K (homogeneousDefects (Graded.mat A) j) +
      finrank K (stumpSpace (Graded.mat A) (Graded.row b) k) ≤ Fintype.card ι := by
  have h := homogeneousDefects_rank_bound (Graded.mat A) (Graded.row b)
    (p:=p) (j:=j) (k:=k) (by intro t ht; rw [algebraWeight_matrix,Graded.row_apply];exact ho t ht) hpay
  simpa only [Module.finrank_fintype_fun_eq_card] using h

/-- A full nilpotent chain and sufficiently many independent stump rows
force every normalized same-order relation through the specified grade. -/
theorem tableau_homogeneousDefects_zero_of_top_chain
    {A : Matrix ι ι K} {b : ι→K} {p j k : ℕ}
    (ho : HasOrder p A b) (hpay : j+k+1≤p)
    (hnil : (Graded.mat A : Module.End K (ι→K))^Fintype.card ι=0)
    (htop : Graded.row b (((Graded.mat A : Module.End K (ι→K))^(Fintype.card ι-1)) 1)≠0)
    (hr : Fintype.card ι≤finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+(p-j-1-k)) :
    homogeneousDefects (Graded.mat A) j=⊥ := by
  refine homogeneousDefects_zero_of_cyclic_rank (Graded.mat A) (Graded.row b) (p:=p)
    (by intro t ht; rw [algebraWeight_matrix,Graded.row_apply];exact ho t ht) ?_ hpay ?_
  · apply dual_cyclic_of_top_chain (Graded.mat A) (Graded.row b) 1
    · simpa only [Module.finrank_fintype_fun_eq_card] using hnil
    · simpa only [Module.finrank_fintype_fun_eq_card] using htop
  · simpa only [Module.finrank_fintype_fun_eq_card] using hr

/-- Every monomial stage defect through the selected grade vanishes
under the same dual rank trigger (C(1), ..., C(j)). -/
theorem tableau_monomial_defects_zero_of_top_chain_rank
    {A : Matrix ι ι K} {b : ι→K} {p j k n : ℕ}
    (ho : HasOrder p A b) (hpay : j+k+1≤p)
    (hnil : (Graded.mat A : Module.End K (ι→K))^Fintype.card ι=0)
    (htop : Graded.row b (((Graded.mat A : Module.End K (ι→K))^(Fintype.card ι-1)) 1)≠0)
    (hr : Fintype.card ι≤finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+(p-j-1-k))
    (hn : n+1≤j) :
    monomialStageDefect A n=0 := by
  have hz := tableau_homogeneousDefects_zero_of_top_chain ho hpay hnil htop hr
  rw [homogeneousDefects_matrix_eq] at hz
  have hm := Graded.zeroSpace_mono A hn (Graded.monomialStageDefect_mem A n)
  rw [hz,Submodule.mem_bot] at hm
  exact hm

/-- At degree two of the normalized stage profiles the first difference
is precisely the usual C(2) residual. -/
theorem c2_mem_homogeneousDefects (A : Matrix ι ι K) :
    (2:K) • Graded.mat A (Graded.nodes A) - (Graded.nodes A)^2 ∈
      homogeneousDefects (Graded.mat A) 2 := by
  rw [homogeneousDefects_matrix_eq]
  have he : (2:K) • Graded.mat A (Graded.nodes A) - (Graded.nodes A)^2 = monomialStageDefect A 1 := by
    funext i
    simp [monomialStageDefect,Graded.nodes,Graded.mat_apply]
  rw [he]
  exact Graded.monomialStageDefect_mem A 1

/-- At grade three, the dual rank test forces C(2). For a fully active
explicit chain this is impossible at the second stage, giving a
dimension obstruction independent of positivity or clock distinctness. -/
theorem tableau_C2_of_top_chain_rank
    {A : Matrix ι ι K} {b : ι→K} {p k : ℕ}
    (ho : HasOrder p A b) (hpay : k+3≤p)
    (hnil : (Graded.mat A : Module.End K (ι→K))^Fintype.card ι=0)
    (htop : Graded.row b (((Graded.mat A : Module.End K (ι→K))^(Fintype.card ι-1)) 1)≠0)
    (hr : Fintype.card ι≤finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+(p-3-k)) :
    (2:K) • Graded.mat A (Graded.nodes A) = (Graded.nodes A)^2 := by
  have hz := tableau_homogeneousDefects_zero_of_top_chain ho (j:=2) (k:=k) (by omega) hnil htop (by omega)
  have h := c2_mem_homogeneousDefects A
  rw [hz,Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

end Tableau

/-- No strictly lower triangular tableau with a nonzero first subdiagonal
can satisfy C(2). This uses only the first two stages. -/
theorem c2_nonzero_of_first_subdiagonal {s : ℕ}
    (A : Matrix (Fin (s+2)) (Fin (s+2)) K)
    (ha : ∀ i j, i≤j → A i j=0) (h21 : A 1 0≠0) :
    (2:K) • Graded.mat A (Graded.nodes A) ≠ (Graded.nodes A)^2 := by
  have hzero (j : Fin (s+2)) : A 0 j=0 := ha 0 j (Fin.zero_le _)
  have hc0 : Graded.nodes A 0=0 := by
    simp [Graded.nodes,Matrix.mulVec,dotProduct,hzero]
  have hp (j : Fin (s+2)) (hj : j≠0) : A 1 j=0 := by
    apply ha
    have hv : j.val≠0 := by intro he; apply hj; exact Fin.ext he
    change 1≤j.val
    omega
  have hc1 : Graded.nodes A 1=A 1 0 := by
    simp only [Graded.nodes,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one]
    rw [Finset.sum_eq_single 0]
    · intro j _ hj
      exact hp j hj
    · simp
  have hAc : Graded.mat A (Graded.nodes A) 1=0 := by
    simp only [Graded.mat_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j=0
    · rw [hj]; simp [hzero]
    · rw [hp j hj,zero_mul]
  intro he
  have h := congrFun he 1
  simp only [Pi.smul_apply,smul_eq_mul,hAc,mul_zero,Pi.pow_apply,hc1] at h
  exact (pow_ne_zero 2 h21) h.symm

/-- An explicit full-chain tableau must leave at least one dimension out
of the paid stump span at every grade where C(2) can be tested. -/
theorem explicit_stump_rank_obstruction {s p k : ℕ}
    {A : Matrix (Fin (s+2)) (Fin (s+2)) K} {b : Fin (s+2)→K}
    (ho : HasOrder p A b) (hpay : k+3≤p)
    (ha : ∀ i j, i≤j → A i j=0) (h21 : A 1 0≠0)
    (hnil : (Graded.mat A : Module.End K (Fin (s+2)→K))^(s+2)=0)
    (htop : Graded.row b (((Graded.mat A : Module.End K (Fin (s+2)→K))^(s+1)) 1)≠0) :
    finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+(p-3-k)<s+2 := by
  by_contra! hr
  have he := tableau_C2_of_top_chain_rank ho hpay
    (by simpa only [Fintype.card_fin] using hnil)
    (by simpa only [Fintype.card_fin,show s+2-1=s+1 by omega] using htop)
    (by simpa only [Fintype.card_fin] using hr)
  exact c2_nonzero_of_first_subdiagonal A ha h21 he

/-- Full-chain explicit specialization: strict lower triangularity provides
nilpotency and a nonzero tall-tree weight forces the first subdiagonal
to be nonzero, using the common chronological support lemmas. -/
theorem explicit_stump_rank_obstruction_fullChain {s p k : ℕ}
    {A : Matrix (Fin (s+2)) (Fin (s+2)) K} {b : Fin (s+2)→K}
    (ho : HasOrder p A b) (hpay : k+3≤p)
    (ha : ∀ i j, i≤j → A i j=0)
    (htop : Graded.row b (((Graded.mat A : Module.End K (Fin (s+2)→K))^(s+1)) 1)≠0) :
    finrank K (stumpSpace (Graded.mat A) (Graded.row b) k)+(p-3-k)<s+2 := by
  have hl : RKCert.StrictLower A := ha
  have hnil : (Graded.mat A : Module.End K (Fin (s+2)→K))^(s+2)=0 := by
    apply LinearMap.ext
    intro v
    funext i
    change ((RKCert.Paired.mat A : Module.End K (Fin (s+2)→K))^(s+2)) v i=0
    exact RKCert.NearOrder.mat_pow_from hl (v:=v) (k:=0) (by intro j hj; omega) (s+2) i (by have:=i.isLt;omega)
  have h21 : A 1 0≠0 := by
    intro hz
    have hfirst : RKCert.NearOrder.ColumnFrom (RKCert.Paired.mat A 1) 2 := by
      intro i hi
      have hi' : i=0 ∨ i=1 := by
        rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi' with rfl|rfl
      · change (∑ j, A 0 j * (1:Fin (s+2)→K) j)=0
        apply Finset.sum_eq_zero
        intro j _
        rw [ha 0 j (Fin.zero_le _),zero_mul]
      · change (∑ j, A 1 j * (1:Fin (s+2)→K) j)=0
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j=0
        · rw [hj,hz,zero_mul]
        · have hv : j.val≠0 := fun h=>hj (Fin.ext h)
          rw [ha 1 j (by change 1≤j.val;omega),zero_mul]
    have hv := RKCert.NearOrder.mat_pow_from hl hfirst s
    have hfull : ((Graded.mat A : Module.End K (Fin (s+2)→K))^(s+1)) 1=0 := by
      rw [pow_succ,Module.End.mul_eq_comp,LinearMap.comp_apply]
      ext i
      exact hv i (by have:=i.isLt;omega)
    rw [hfull,map_zero] at htop
    exact htop rfl
  exact explicit_stump_rank_obstruction ho hpay ha h21 hnil htop

end
end RKResearch.Certified.FilteredStump
