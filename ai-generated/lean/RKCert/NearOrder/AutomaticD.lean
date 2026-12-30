module
public import RKCert.NearOrder.ExactSpineWindow
public import RKCert.OperatorFiltration
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace RKCert.NearOrder
open RKCert.Paired Module
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000

section Algebra
variable {K : Type*} [Field K] {s : ℕ}

/-- A finite test matrix gives a lower bound on the stage-space dimension,
even if the tests are arbitrary linear functionals rather than coordinates. -/
theorem finrank_ge_of_pairing {V I : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] [DecidableEq I]
    (U : Submodule K V) (x : I→V) (f : I→V→ₗ[K] K)
    (hx : ∀ j, x j∈U)
    (hd : (Matrix.of (fun i j=>f i (x j)) : Matrix I I K).det≠0) :
    Fintype.card I≤finrank K U := by
  let F : U→ₗ[K](I→K) :=
    {toFun:=fun u i=>f i u.val
     map_add':=by intro u v; ext i; exact map_add (f i) u.val v.val
     map_smul':=by intro t u; ext i; exact map_smul (f i) t u.val}
  let y : I→U := fun j=>⟨x j,hx j⟩
  have h : LinearIndependent K (F ∘ y) := Matrix.linearIndependent_cols_of_det_ne_zero hd
  exact (LinearIndependent.of_comp F h).fintype_card_le_finrank

/-- A full chain with nonzero elementary weight makes the starting vector
cyclic. Each diagonal entry of the chain matrix is detected by the
reverse chain even if there are zero weights elsewhere. -/
theorem fullChain_independent {A : Fin s→Fin s→K} {b : Vec K s}
    (ha : StrictLower A)
    (hchain : row b (((mat A : Module.End K (Vec K s))^(s-1)) 1)≠0) :
    LinearIndependent K (fun i : Fin s => ((mat A : Module.End K (Vec K s))^i.val) 1) := by
  let w : Fin s→Vec K s := fun i=>((mat A : Module.End K (Vec K s))^i.val) 1
  have hsupp (i : Fin s) : ColumnFrom (w i) i.val := by
    simpa [w] using mat_pow_from ha (v:=(1:Vec K s)) (k:=0) (by intro j hj; omega) i.val
  have hdiag (i : Fin s) : w i i≠0 := by
    let r := ((transposeLin A : Module.End K (Vec K s))^(s-1-i.val)) b
    have hr : RowThrough r i.val := fun j hj=>transpose_pow_zero_at_late ha b _ j (by have:=i.isLt; omega)
    have h := row_flip_transpose_pow A b (w i) (s-1-i.val)
    change row r (w i)=_ at h
    rw [row_at_single hr (hsupp i)] at h
    change r i*w i i = row b (((mat A : Module.End K (Vec K s))^(s-1-i.val)) (((mat A : Module.End K (Vec K s))^i.val) 1)) at h
    rw [matPow_comp,show s-1-i.val+i.val=s-1 by have:=i.isLt;omega] at h
    exact (mul_ne_zero_iff.mp (h.symm ▸ hchain)).2
  let M : Matrix (Fin s) (Fin s) K := Matrix.of (fun i j=>w j i)
  have ht : M.IsLowerTriangular := by
    intro i j hij
    exact hsupp j i hij
  have hd : M.det≠0 := by
    rw [Matrix.det_of_lowerTriangular M ht]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>hdiag i)
  exact Matrix.linearIndependent_cols_of_det_ne_zero hd

/-- Both extension and rooted sum with a two-vertex tree cost one vertex. -/
def paidTreeOperators (A : Fin s→Fin s→K) : Set (Module.End K (Vec K s)) :=
  {mat A,diag (nodes A)}

theorem paidTreeOperators_step (A : Fin s→Fin s→K) (j : ℕ)
    (E : Module.End K (Vec K s)) (he : E∈paidTreeOperators A) :
    treeSpace A j≤(treeSpace A (j+1)).comap E := by
  simp only [paidTreeOperators,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl|rfl
  · exact mat_treeSpace A j
  · exact diag_treeSpace A j

theorem treeSpace_operatorHull_top_of_cyclic {A : Fin s→Fin s→K}
    (hcyclic : LinearIndependent K (fun i : Fin s => ((mat A : Module.End K (Vec K s))^i.val) 1))
    (j : ℕ) :
    LinearFiltration.operatorHull (paidTreeOperators A) (treeSpace A j)=⊤ := by
  have hleaf : stageWeight A Tree.leaf=(1:Vec K s) := by ext i; simp [stageWeight]
  apply LinearFiltration.operatorHull_eq_top_of_independent_powers
    (paidTreeOperators A) (treeSpace A j) (D:=mat A) (v:=1)
    (by simp [paidTreeOperators]) (by rw [←hleaf]; exact stageWeight_mem_space A Tree.leaf (by change 1≤j+1;omega)) s
    (by simp) hcyclic

/-- An increasing family of tree spaces cannot plateau below full stage
dimension when the constant vector is cyclic for the stage matrix. -/
theorem treeSpace_strict_of_cyclic {A : Fin s→Fin s→K}
    (hcyclic : LinearIndependent K (fun i : Fin s => ((mat A : Module.End K (Vec K s))^i.val) 1))
    (j : ℕ) (hproper : treeSpace A j≠⊤) : treeSpace A j<treeSpace A (j+1) :=
  LinearFiltration.strict_of_hull_top _ _ (fun _ _ h=>treeSpace_mono A h)
    (paidTreeOperators_step A) j (treeSpace_operatorHull_top_of_cyclic hcyclic j) hproper

/-- Tree-space rank growth up to its initial two-operator hull; no cyclicity
assumption is needed. -/
theorem treeSpace_rank_growth_hull (A : Fin s→Fin s→K) (j k : ℕ) :
    min (finrank K (LinearFiltration.operatorHull (paidTreeOperators A) (treeSpace A j)))
      (finrank K (treeSpace A j)+k)≤finrank K (treeSpace A (j+k)) :=
  LinearFiltration.rank_growth _ _ (fun _ _ h=>treeSpace_mono A h) (paidTreeOperators_step A) j k

/-- Each new grade buys a further dimension until the width is reached. -/
theorem treeSpace_rank_growth_cyclic {A : Fin s→Fin s→K}
    (hcyclic : LinearIndependent K (fun i : Fin s => ((mat A : Module.End K (Vec K s))^i.val) 1))
    (j k : ℕ) :
    min s (finrank K (treeSpace A j)+k)≤finrank K (treeSpace A (j+k)) := by
  have h := LinearFiltration.rank_growth_of_hull_top (paidTreeOperators A) (treeSpace A)
    (fun _ _ h=>treeSpace_mono A h) (paidTreeOperators_step A) j k
    (treeSpace_operatorHull_top_of_cyclic hcyclic j)
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h

/-- Strict triangularity and a nonzero full chain are sufficient for the
cyclic rank-growth theorem, but are not required by that theorem. -/
theorem treeSpace_rank_growth_fullChain {A : Fin s→Fin s→K} {b : Vec K s}
    (ha : StrictLower A)
    (hchain : row b (((mat A : Module.End K (Vec K s))^(s-1)) 1)≠0)
    (j k : ℕ) :
    min s (finrank K (treeSpace A j)+k)≤finrank K (treeSpace A (j+k)) :=
  treeSpace_rank_growth_cyclic (fullChain_independent ha hchain) j k

/-- Two independent diagonal pairing blocks and a vanishing cross block
give the sum of their dimensions. The other cross block is arbitrary. -/
theorem finrank_ge_of_block_pairing {V I J : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : Submodule K V) (x : I→V) (y : J→V)
    (f : I→V→ₗ[K] K) (g : J→V→ₗ[K] K)
    (hx : ∀ i, x i∈U) (hy : ∀ j, y j∈U)
    (hz : ∀ i j, f i (y j)=0)
    (hd : (Matrix.of (fun i j=>f i (x j)) : Matrix I I K).det≠0)
    (he : (Matrix.of (fun i j=>g i (y j)) : Matrix J J K).det≠0) :
    Fintype.card I+Fintype.card J≤finrank K U := by
  let X := Sum.elim x y
  let F := Sum.elim f g
  have hm : (Matrix.of (fun i j=>F i (X j)) : Matrix (I⊕J) (I⊕J) K)=
      Matrix.fromBlocks (Matrix.of (fun i j=>f i (x j))) 0
        (Matrix.of (fun i j=>g i (x j))) (Matrix.of (fun i j=>g i (y j))) := by
    ext i j
    cases i <;> cases j <;> simp [F,X,hz]
  have hdet : (Matrix.of (fun i j=>F i (X j)) : Matrix (I⊕J) (I⊕J) K).det≠0 := by
    rw [hm,Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hd he
  simpa only [Fintype.card_sum] using
    finrank_ge_of_pairing U X F (by intro i; cases i; exact hx _; exact hy _) hdet

/-- The denominator-cleared D(q) residual on stage weight vectors. -/
def scaledDDefect (A : Fin s→Fin s→K) (b : Vec K s) (q : ℕ) :
    Vec K s→ₗ[K] K :=
  (q:K) • ((probe A b (q-1)).comp (mat A))-row b+probe A b q

theorem weight_addLeaves_probe (A : Fin s→Fin s→K) (b : Vec K s) (q : ℕ) (t : Tree) :
    weight A b (Tree.addLeaves q t)=probe A b q (stageWeight A t) := by
  simp only [weight,probe,row_apply,stageWeight_addLeaves]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem extension_child_density (t : Tree) : (Tree.attach t .leaf).childDensityProduct=t.density := by
  simp [Tree.childDensityProduct,Tree.density]

/-- Exact order pays for every D(q) pairing through the appropriate grade,
not only the familiar D(1) and D(2) defects. -/
theorem scaledDDefect_annih {A : Fin s→Fin s→K} {b : Vec K s} {p j q : ℕ}
    (ho : HasTreeOrderAtLeast A b p) (hq : 0<q) (hj : j+q+1≤p) :
    treeSpace A j≤(scaledDDefect A b q).ker := by
  apply Submodule.span_le.mpr
  rintro v ⟨t,ht,rfl⟩
  have h0 := ho t (by omega)
  have h1 := ho (Tree.addLeaves (q-1) (Tree.attach t .leaf))
    (by rw [Tree.order_addLeaves]; change q-1+(t.order+1)≤p;omega)
  have h2 := ho (Tree.addLeaves q t) (by rw [Tree.order_addLeaves];omega)
  have hh : q-1+(Tree.attach t .leaf).order=q+t.order := by change q-1+(t.order+1)=_;omega
  rw [Tree.density_addLeaves,hh,extension_child_density,Nat.cast_mul,Nat.cast_add,
    weight_addLeaves_probe] at h1
  rw [Tree.density_addLeaves,Nat.cast_mul,Nat.cast_add,weight_addLeaves_probe] at h2
  have hm : mat A (stageWeight A t)=stageWeight A (.attach t .leaf) := by
    ext i; simp [stageWeight]
  rw [←hm] at h1
  change (t.density:K)*row b (stageWeight A t)=1 at h0
  have hd : (t.density:K)=(t.order:K)*(t.childDensityProduct:K) := by rw [Tree.density,Nat.cast_mul]
  have hn : ((q:K)+(t.order:K))*(t.density:K)≠0 :=
    (mul_ne_zero_iff.mp (h1.symm ▸ one_ne_zero)).1
  apply LinearMap.mem_ker.mpr
  apply (mul_eq_zero.mp (?_ : ((q:K)+(t.order:K))*(t.density:K)*scaledDDefect A b q (stageWeight A t)=0)).resolve_left hn
  simp only [scaledDDefect,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rw [hd] at h0 h1 ⊢
  linear_combination (q:K)*h1-((q:K)+(t.order:K))*h0+(t.order:K)*h2

/-- General two-operator rank trigger for the simplifying assumption D(q):
after paying for q more vertices, every remaining stage direction must
already be spanned. No sign, clock-separation or positivity assumption. -/
theorem automaticD_of_operatorHull_rank {A : Fin s→Fin s→K} {b : Vec K s} {p j q : ℕ}
    (ho : HasTreeOrderAtLeast A b p)
    (hhull : LinearFiltration.operatorHull (paidTreeOperators A) (treeSpace A j)=⊤)
    (hq : 0<q) (hj : j+q+1≤p)
    (hrank : s≤finrank K (treeSpace A j)+(p-q-1-j)) :
    scaledDDefect A b q=0 := by
  have h := treeSpace_rank_growth_hull A j (p-q-1-j)
  rw [hhull,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  rw [show j+(p-q-1-j)=p-q-1 by omega,min_eq_left hrank] at h
  have ht : treeSpace A (p-q-1)=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h
  have hb := scaledDDefect_annih ho (j:=p-q-1) hq (by omega)
  rw [ht] at hb
  apply LinearMap.ext
  intro v
  exact LinearMap.mem_ker.mp (hb (Submodule.mem_top : v∈⊤))

/-- General full-chain rank trigger for the simplifying assumption D(q):
after paying for q more vertices, every remaining stage direction must
already be spanned. No sign, clock-separation or positivity assumption. -/
theorem automaticD_of_cyclic_rank {A : Fin s→Fin s→K} {b : Vec K s} {p j q : ℕ}
    (ho : HasTreeOrderAtLeast A b p)
    (hcyclic : LinearIndependent K (fun i : Fin s => ((mat A : Module.End K (Vec K s))^i.val) 1))
    (hq : 0<q) (hj : j+q+1≤p)
    (hrank : s≤finrank K (treeSpace A j)+(p-q-1-j)) :
    scaledDDefect A b q=0 :=
  automaticD_of_operatorHull_rank ho (treeSpace_operatorHull_top_of_cyclic hcyclic j) hq hj hrank

theorem automaticD_of_rank {A : Fin s→Fin s→K} {b : Vec K s} {p j q : ℕ}
    (ha : StrictLower A) (ho : HasTreeOrderAtLeast A b p)
    (hchain : row b (((mat A : Module.End K (Vec K s))^(s-1)) 1)≠0)
    (hq : 0<q) (hj : j+q+1≤p)
    (hrank : s≤finrank K (treeSpace A j)+(p-q-1-j)) :
    scaledDDefect A b q=0 :=
  automaticD_of_cyclic_rank ho (fullChain_independent ha hchain) hq hj hrank

/-- The ordinary D(1) residual, equivalent to the scaled D(1). -/
def d1Defect (A : Fin s→Fin s→K) (b : Vec K s) : Vec K s→ₗ[K] K :=
  (row b).comp (mat A)-row b+(row b).comp (diag (nodes A))

theorem scaledDDefect_one (A : Fin s→Fin s→K) (b : Vec K s) :
    scaledDDefect A b 1=d1Defect A b := by
  apply LinearMap.ext
  intro v
  simp [scaledDDefect,d1Defect,probe,row_apply,diag_apply,mul_assoc]

/-- The six-column order-four criterion is the special case of the
general D(q) trigger with q=1 and exact order s-1. -/
theorem automaticD1_of_rank_four {A : Fin s→Fin s→K} {b : Vec K s}
    (ha : StrictLower A) (hs : 6≤s)
    (ho : HasTreeOrderAtLeast A b (s-1))
    (hchain : row b (((mat A : Module.End K (Vec K s))^(s-1)) 1)≠0)
    (hrank : 6≤finrank K (treeSpace A 3)) : d1Defect A b=0 := by
  rw [←scaledDDefect_one]
  exact automaticD_of_rank (j:=3) ha ho hchain (by decide) (by omega) (by omega)

end Algebra
section MomentRead
variable {K : Type*} [Field K] {s : ℕ}

/-- Powers of diagonal multiplication, for the tree/stump word interface. -/
theorem diag_pow_apply (c v : Vec K s) (j : ℕ) :
    ((diag c : Module.End K (Vec K s))^j) v=diag (fun i=>c i^j) v := by
  induction j with
  | zero => ext i; simp [Module.End.one_eq_id]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,ih]
    ext i
    simp [pow_succ,mul_assoc,mul_comm,mul_left_comm]

theorem spine_read_inv {A : Fin s→Fin s→K} {b : Vec K s} {p : ℕ}
    (ho : HasTreeOrderAtLeast A b p) (r j k : ℕ) (h : k+j+r+1≤p) :
    row b (((mat A : Module.End K (Vec K s))^r)
      (((diag (nodes A) : Module.End K (Vec K s))^j)
        (((mat A : Module.End K (Vec K s))^k) 1))) =
      ((spineTree r j k).density : K)⁻¹ := by
  rw [diag_pow_apply,←stageWeight_spineTree]
  exact inv_eq_of_mul_eq_one_right (ho (spineTree r j k) (by simpa using h)) |>.symm

theorem effective_read {A : Fin s→Fin s→K} {b : Vec K s} {p : ℕ}
    (ho : HasTreeOrderAtLeast A b (p-1)) (m j k q : ℕ)
    (hm : m≤p) (hq : 1≤q) (hg : j+k+1+q=m) :
    row (tallRow A b p m)
      (((diag (nodes A) : Module.End K (Vec K s))^j)
        (((mat A : Module.End K (Vec K s))^k) 1)) =
      riseScalar (k:K) j * fallScalar (p:K) q := by
  have hread : row (tallRow A b p m)
      (diag (fun i=>nodes A i^j) (((mat A : Module.End K (Vec K s))^k) 1)) =
      spineMoment A b p (p-m) j k := by
    simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply,Nat.add_zero] using
      tallRow_spine A b p m 0 j k
  rw [diag_pow_apply,hread]
  exact spineMoment_targetDeficit_of_condition (p-m) j k q (by omega)
    (ho _ (by rw [order_spineTree];omega))

end MomentRead

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive-definite tail pairing, in a square-root-free form valid
over every ordered field. -/
theorem tail_pairing_det_ne_zero (p χ U u : K)
    (hχ : 0<χ) (hu : u≠0)
    (ht : p^2<4*p*(p-5)*χ+16*χ^2) :
    (!![χ,p*U,0;
       1/24,(U+(p-4)*u)/6,(U+(p-5)*u)/24;
       1/30,(3*U+(3*p-11)*u)/24,(4*U+(4*p-19)*u)/120] :
       Matrix (Fin 3) (Fin 3) K).det≠0 := by
  let q := χ*U^2+((2*p-10)*χ-p)*U*u+(p^2-10*p+29)*χ*u^2
  have he : 4*χ*q=(2*χ*U+((2*p-10)*χ-p)*u)^2+
      (4*p*(p-5)*χ+16*χ^2-p^2)*u^2 := by dsimp [q];ring
  have hpos : 0<4*χ*q := by
    rw [he]
    apply add_pos_of_nonneg_of_pos (sq_nonneg _)
    exact mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hu)
  have hq : q≠0 := by intro h; rw [h,mul_zero] at hpos; exact (lt_irrefl _ hpos)
  have hdet : (!![χ,p*U,0;
       1/24,(U+(p-4)*u)/6,(U+(p-5)*u)/24;
       1/30,(3*U+(3*p-11)*u)/24,(4*U+(4*p-19)*u)/120] :
       Matrix (Fin 3) (Fin 3) K).det=q/2880 := by
    rw [Matrix.det_fin_three]
    simp [q]; ring
  rw [hdet]
  exact div_ne_zero hq (by norm_num)

/-- Automatic D(1) for an exact-order-(s-1) tableau of width s.
The condition is the algebraic equivalent of the positive-root
threshold in the written proof, without requiring square roots. -/
theorem automaticD1_near_fullChain {s : ℕ} {A : Fin s→Fin s→K} {b : Vec K s}
    (ha : StrictLower A) (hs : 6≤s) (ho : HasTreeOrderAtLeast A b (s-1))
    (hχ : 0<(s.factorial:K)*row b (((mat A : Module.End K (Vec K s))^(s-1)) 1))
    (ht : (s:K)^2<4*(s:K)*((s:K)-5)*
      ((s.factorial:K)*row b (((mat A : Module.End K (Vec K s))^(s-1)) 1))+
      16*((s.factorial:K)*row b (((mat A : Module.End K (Vec K s))^(s-1)) 1))^2) :
    d1Defect A b=0 := by
  let M : Module.End K (Vec K s) := mat A
  let c := nodes A
  let d := M c
  let e := M d
  let C : Module.End K (Vec K s) := diag c
  let χ := (s.factorial:K)*row b ((M^(s-1)) 1)
  change 0<χ at hχ
  change (s:K)^2<4*(s:K)*((s:K)-5)*χ+16*χ^2 at ht
  have hχne : χ≠0 := ne_of_gt hχ
  have hchain : row b ((M^(s-1)) 1)≠0 := (mul_ne_zero_iff.mp hχne).2
  have hM1 : M 1=c := by ext i; simp [M,c,nodes]
  have hM2 : (M^2) 1=d := by rw [pow_two,Module.End.mul_eq_comp,LinearMap.comp_apply,hM1]
  have hM3 : (M^3) 1=e := by rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,hM2]
  have hcfrom : ColumnFrom c 1 := by
    rw [←hM1]
    simpa only [pow_one,Nat.zero_add] using mat_pow_from ha (v:=(1:Vec K s)) (k:=0) (by intro j hj;omega) 1
  have hdfrom : ColumnFrom d 2 := mat_from_succ ha hcfrom
  have hefrom : ColumnFrom e 3 := mat_from_succ ha hdfrom
  let i1 : Fin s := ⟨1,by omega⟩
  let i2 : Fin s := ⟨2,by omega⟩
  let u := c i1
  let N := tallRow A b s 3
  let D := tallRow A b s 4
  have hN : RowThrough N 2 := tallRow_through ha b 3 (by omega) (by omega)
  have hD : RowThrough D 3 := tallRow_through ha b 4 (by omega) (by omega)
  have hNd : row N d=χ := by
    dsimp only [N]
    rw [tallRow_pair,←hM2,matPow_comp,show s-3+2=s-1 by omega]
  have hDe : row D e=χ := by
    dsimp only [D]
    rw [tallRow_pair,←hM3,matPow_comp,show s-4+3=s-1 by omega]
  have hN2 : N i2*d i2=χ := by
    rw [←hNd]
    exact (row_at_single hN hdfrom).symm
  have hnN : N i2≠0 := (mul_ne_zero_iff.mp (hN2.symm ▸ hχne)).1
  have hnd : d i2≠0 := (mul_ne_zero_iff.mp (hN2.symm ▸ hχne)).2
  have hd2 : d i2=A i2 i1*u := mat_at_first ha hcfrom (by rfl)
  have hu : u≠0 := by rw [hd2] at hnd; exact (mul_ne_zero_iff.mp hnd).2
  let a := row N (C c-u • c)/χ
  let P := C c-u • c-a • d
  let U := 2-((s:K)-1)*u-a
  have hNP : row N P=0 := by
    dsimp only [P]
    rw [map_sub,map_sub,map_smul,map_smul,hNd,smul_eq_mul,smul_eq_mul]
    have hh : a*χ=row N (C c-u • c) := div_mul_cancel₀ _ hχne
    rw [map_sub,map_smul,smul_eq_mul] at hh
    linear_combination -hh
  have Pfrom2 : ColumnFrom P 2 := by
    intro i hi
    by_cases h1 : i.val<1
    · simp [P,C,diag_apply,hcfrom i h1,hdfrom i hi]
    · have hij : i=i1 := Fin.ext (by dsimp [i1];omega)
      subst i
      simp [P,C,diag_apply,u,hdfrom i1 hi]
  have hp2 : P i2=0 := by
    have hh := row_at_single (i:=i2) hN Pfrom2
    change row N P=N i2*P i2 at hh
    rw [hNP] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hnN
  have Pfrom : ColumnFrom P 3 := by
    intro i hi
    by_cases hh : i.val<2
    · exact Pfrom2 i hh
    · have h : i=i2 := Fin.ext (by dsimp [i2];omega)
      rw [h,hp2]
  have APfrom : ColumnFrom (M P) 4 := mat_from_succ ha Pfrom
  have hDAP : row D (M P)=0 := by
    rw [row_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val<4
    · rw [APfrom i hi,mul_zero]
    · rw [hD i (by omega),zero_mul]
  have hDcc : row D (C c)=2*(s:K) := by
    have h := effective_read ho 4 1 1 1 (by omega) (by decide) (by decide)
    norm_num [riseScalar,fallScalar] at h
    simpa [D,C,M,c,nodes] using h
  have hDc : row D c=(s:K)*((s:K)-1) := by
    have h := effective_read ho 4 0 1 2 (by omega) (by decide) (by decide)
    simpa [D,M,c,pow_one,hM1,riseScalar,fallScalar,Module.End.one_eq_id,mul_comm] using h
  have hDd : row D d=(s:K) := by
    have h := effective_read ho 4 0 2 1 (by omega) (by decide) (by decide)
    simpa [D,M,c,hM2,riseScalar,fallScalar,Module.End.one_eq_id] using h
  have hDP : row D P=(s:K)*U := by
    simp only [P,map_sub,map_smul,smul_eq_mul,hDcc,hDc,hDd,U]
    ring
  have b_c : row b c=1/2 := by
    have h := spine_read_inv ho 0 0 1 (by omega)
    simpa only [pow_zero,pow_one,Module.End.one_eq_id,LinearMap.id_apply,
      show mat A 1=c from hM1,show (spineTree 0 0 1).density=2 by decide, Nat.cast_ofNat,inv_eq_one_div] using h
  have b_cc : row b (C c)=1/3 := by
    have h := spine_read_inv ho 0 1 1 (by omega)
    simpa only [pow_zero,pow_one,Module.End.one_eq_id,LinearMap.id_apply,
      show mat A 1=c from hM1,show (spineTree 0 1 1).density=3 by decide,Nat.cast_ofNat,inv_eq_one_div] using h
  have b_d : row b d=1/6 := by
    have h := spine_read_inv ho 0 0 2 (by omega)
    simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      show (mat A^2) 1=d from hM2,show (spineTree 0 0 2).density=6 by decide,Nat.cast_ofNat,inv_eq_one_div] using h
  have b_e : row b e=1/24 := by
    have h := spine_read_inv ho 0 0 3 (by omega)
    simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      show (mat A^3) 1=e from hM3,show (spineTree 0 0 3).density=24 by decide,Nat.cast_ofNat,inv_eq_one_div] using h
  have b_Acc : row b (M (C c))=1/12 := by
    have h := spine_read_inv ho 1 1 1 (by omega)
    simpa only [pow_one,show mat A 1=c from hM1,show (spineTree 1 1 1).density=12 by decide,Nat.cast_ofNat,inv_eq_one_div] using h
  have b_Ccc : row b (C (C c))=1/4 := by
    have h := spine_read_inv ho 0 2 1 (by omega)
    simpa only [pow_zero,pow_one,Module.End.one_eq_id,LinearMap.id_apply,
      show mat A 1=c from hM1,pow_two,Module.End.mul_eq_comp,LinearMap.comp_apply,
      show (spineTree 0 2 1).density=4 by decide,Nat.cast_ofNat,inv_eq_one_div] using h
  have b_Cd : row b (C d)=1/8 := by
    have h := spine_read_inv ho 0 1 2 (by omega)
    simpa only [pow_zero,pow_one,Module.End.one_eq_id,LinearMap.id_apply,
      show (mat A^2) 1=d from hM2,show (spineTree 0 1 2).density=8 by decide,Nat.cast_ofNat,inv_eq_one_div] using h
  have b_Ce : row b (C e)=1/30 := by
    have h := spine_read_inv ho 0 1 3 (by omega)
    simpa only [pow_zero,pow_one,Module.End.one_eq_id,LinearMap.id_apply,
      show (mat A^3) 1=e from hM3,show (spineTree 0 1 3).density=30 by decide,Nat.cast_ofNat,inv_eq_one_div] using h
  have b_CAcc : row b (C (M (C c)))=1/15 := by
    have h := ho (Tree.addLeaves 1 (spineTree 1 1 1)) (by rw [Tree.order_addLeaves,order_spineTree];omega)
    rw [show (Tree.addLeaves 1 (spineTree 1 1 1)).density=15 by decide,Nat.cast_ofNat] at h
    change (15:K)*row b (stageWeight A (Tree.addLeaves 1 (spineTree 1 1 1)))=1 at h
    have hv : stageWeight A (Tree.addLeaves 1 (spineTree 1 1 1))=C (M (C c)) := by
      ext i
      rw [stageWeight_addLeaves,stageWeight_spineTree]
      simp only [pow_one,show mat A 1=c from hM1,diag_apply]
      rfl
    rw [hv] at h
    linear_combination h/15
  have b_P : row b P=(U+((s:K)-4)*u)/6 := by
    simp only [P,map_sub,map_smul,smul_eq_mul,b_cc,b_c,b_d,U];ring
  have b_AP : row b (M P)=(U+((s:K)-5)*u)/24 := by
    simp only [P,map_sub,map_smul,smul_eq_mul,b_Acc,show M c=d from rfl,show M d=e from rfl,b_d,b_e,U];ring
  have b_CP : row b (C P)=(3*U+(3*(s:K)-11)*u)/24 := by
    simp only [P,map_sub,map_smul,smul_eq_mul,b_Ccc,b_cc,b_Cd,U];ring
  have b_CAP : row b (C (M P))=(4*U+(4*(s:K)-19)*u)/120 := by
    simp only [P,map_sub,map_smul,smul_eq_mul,b_CAcc,show M c=d from rfl,show M d=e from rfl,b_Cd,b_Ce,U];ring
  let head : Fin 3→Vec K s := ![1,c,d]
  let tail : Fin 3→Vec K s := ![e,P,M P]
  let site (i:Fin 3) : Fin s := ⟨i.val,by omega⟩
  let f : Fin 3→Vec K s→ₗ[K] K := fun i=>LinearMap.proj (site i)
  let g : Fin 3→Vec K s→ₗ[K] K := ![row D,row b,(row b).comp C]
  have hhead : (Matrix.of (fun i j=>f i (head j)) : Matrix (Fin 3) (Fin 3) K).det≠0 := by
    have h0 : c (site 0)=0 := hcfrom _ (by change 0<1;omega)
    have h1 : d (site 0)=0 := hdfrom _ (by change 0<2;omega)
    have h2 : d (site 1)=0 := hdfrom _ (by change 1<2;omega)
    have heq : (Matrix.of (fun i j=>f i (head j)) : Matrix (Fin 3) (Fin 3) K).det=u*d i2 := by
      rw [Matrix.det_fin_three]
      simp [f,head,LinearMap.proj_apply,h0,h1,h2,show site 1=i1 from rfl,show site 2=i2 from rfl,show d i1=0 from h2,u]
    rw [heq]
    exact mul_ne_zero hu hnd
  have htail : (Matrix.of (fun i j=>g i (tail j)) : Matrix (Fin 3) (Fin 3) K).det≠0 := by
    have heq : (Matrix.of (fun i j=>g i (tail j)) : Matrix (Fin 3) (Fin 3) K)=
      !![χ,(s:K)*U,0;1/24,(U+((s:K)-4)*u)/6,(U+((s:K)-5)*u)/24;
        1/30,(3*U+(3*(s:K)-11)*u)/24,(4*U+(4*(s:K)-19)*u)/120] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g,tail,hDe,hDP,hDAP,b_e,b_P,b_AP,b_Ce,b_CP,b_CAP]
    rw [heq]
    exact tail_pairing_det_ne_zero (s:K) χ U u hχ hu ht
  have hcross (i j : Fin 3) : f i (tail j)=0 := by
    fin_cases j
    · exact hefrom _ (by dsimp [site];omega)
    · exact Pfrom _ (by dsimp [site];omega)
    · exact APfrom _ (by dsimp [site];omega)
  have chain_mem (k : ℕ) : (M^k) 1∈treeSpace A k := by
    rw [show (M^k) 1=stageWeight A (Tree.chain k) from (stageWeight_chain_lin A k).symm]
    exact stageWeight_mem_space A _ (by simp)
  have one_mem : (1:Vec K s)∈treeSpace A 0 := by simpa [Module.End.one_eq_id] using chain_mem 0
  have c_mem : c∈treeSpace A 1 := by simpa [hM1] using chain_mem 1
  have d_mem : d∈treeSpace A 2 := by simpa only [hM2] using chain_mem 2
  have e_mem : e∈treeSpace A 3 := by simpa only [hM3] using chain_mem 3
  have P_mem : P∈treeSpace A 2 := by
    apply (treeSpace A 2).sub_mem
    · apply (treeSpace A 2).sub_mem
      · exact diag_treeSpace A 1 c_mem
      · exact (treeSpace A 2).smul_mem _ (treeSpace_mono A (by decide : 1≤2) c_mem)
    · exact (treeSpace A 2).smul_mem _ d_mem
  have hmemx (i : Fin 3) : head i∈treeSpace A 3 := by
    fin_cases i
    · exact treeSpace_mono A (by decide : 0≤3) one_mem
    · exact treeSpace_mono A (by decide : 1≤3) c_mem
    · exact treeSpace_mono A (by decide : 2≤3) d_mem
  have hmemy (i : Fin 3) : tail i∈treeSpace A 3 := by
    fin_cases i
    · exact e_mem
    · exact treeSpace_mono A (by decide : 2≤3) P_mem
    · exact mat_treeSpace A 2 P_mem
  have hrank : 6≤finrank K (treeSpace A 3) := by
    simpa only [Fintype.card_fin] using finrank_ge_of_block_pairing (treeSpace A 3) head tail f g hmemx hmemy hcross hhead htail
  exact automaticD1_of_rank_four ha hs ho hchain hrank

/-- A simple order-independent sufficient tall-tree error bound:
the normalized tall weight need only be at least 15/16. -/
theorem automaticD1_tall_ge_fifteen_sixteenths {s : ℕ} {A : Fin s→Fin s→K} {b : Vec K s}
    (ha : StrictLower A) (hs : 6≤s) (ho : HasTreeOrderAtLeast A b (s-1))
    (hc : 15/16≤(s.factorial:K)*row b (((mat A : Module.End K (Vec K s))^(s-1)) 1)) :
    d1Defect A b=0 := by
  let χ := (s.factorial:K)*row b (((mat A : Module.End K (Vec K s))^(s-1)) 1)
  change 15/16≤χ at hc
  have hp : (6:K)≤s := by exact_mod_cast hs
  apply automaticD1_near_fullChain ha hs ho
  · change 0<χ; linarith
  · change (s:K)^2<4*(s:K)*((s:K)-5)*χ+16*χ^2
    let x := χ-15/16
    let y := (s:K)-6
    have hx : 0≤x := by dsimp [x];linarith
    have hy : 0≤y := by dsimp [y];linarith
    have hp' : 0≤(s:K)-5 := by linarith
    have hp0 : 0≤(s:K) := by positivity
    have he : 4*(s:K)*((s:K)-5)*χ+16*χ^2-(s:K)^2=
        (11/4)*y^2+(57/4)*y+9/16+4*(s:K)*((s:K)-5)*x+16*x^2+30*x := by
      dsimp [x,y];ring
    have hpos : 0<4*(s:K)*((s:K)-5)*χ+16*χ^2-(s:K)^2 := by
      rw [he]
      positivity
    exact sub_pos.mp hpos

end Ordered
#print axioms automaticD_of_cyclic_rank
#print axioms treeSpace_rank_growth_cyclic
#print axioms automaticD_of_rank
#print axioms scaledDDefect_annih
#print axioms automaticD1_tall_ge_fifteen_sixteenths
#print axioms automaticD1_near_fullChain
#print axioms tail_pairing_det_ne_zero
#print axioms finrank_ge_of_block_pairing
#print axioms finrank_ge_of_pairing
#print axioms fullChain_independent
#print axioms treeSpace_rank_growth_fullChain
#print axioms automaticD1_of_rank_four
end RKCert.NearOrder
