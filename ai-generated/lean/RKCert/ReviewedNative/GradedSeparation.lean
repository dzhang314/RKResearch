module
public import RKCert.ReviewedNative.GradedDefects
public import RKCert.ReviewedNative.FiniteCauchy
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Native polynomial-plus-defect decomposition and exact midpoint rank -/
namespace RKResearch.Certified.Graded
open RKResearch FiniteRootedTree Module
open scoped FiniteRootedTree Matrix

section Ring
variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {A : Matrix ι ι R} {b : ι → R} {p : ℕ}

/-- The genuine stage evaluations of coefficient vectors through degree q. -/
def coeffEval (A : Matrix ι ι R) (q : ℕ) : (Fin (q+1) → R) →ₗ[R] (ι→R) :=
  Fintype.linearCombination R (fun j:Fin (q+1) => normTree A (clockTree j.val))

theorem coeffEval_apply (A : Matrix ι ι R) (q : ℕ) (a : Fin (q+1)→R) :
    coeffEval A q a=∑ j:Fin (q+1),a j • normTree A (clockTree j.val) := rfl

theorem coeffEval_single (A : Matrix ι ι R) (q : ℕ) (j : Fin (q+1)) :
    coeffEval A q (Pi.single j 1)=normTree A (clockTree j.val) := by
  rw [coeffEval,Fintype.linearCombination_apply_single,one_smul]

theorem coeffEval_mem_treeSpace (A : Matrix ι ι R) (q : ℕ) (a : Fin (q+1)→R) :
    coeffEval A q a∈treeSpace A q := by
  rw [coeffEval_apply]
  apply (treeSpace A q).sum_mem
  intro j _
  apply (treeSpace A q).smul_mem
  apply (treeSpace A q).smul_mem
  exact Φ_mem_treeSpace A _ (by rw [order_clockTree]; have :=j.isLt; omega)

/-- Tree space is literally the sum of the clock polynomial image and the
homogeneous defect span. The forest-factorial unit is derived from order. -/
theorem treeSpace_coeff_sup (ho:HasOrder p A b) {q:ℕ} (pay:q+1≤p) :
    treeSpace A q=(coeffEval A q).range⊔zeroSpace A q := by
  apply le_antisymm _ (sup_le ?_ (zeroSpace_le_treeSpace A q))
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    have hpos := t.order.pos
    let j : Fin (q+1) := ⟨(t.order:ℕ)-1,by omega⟩
    have horder : t.order=(clockTree j.val).order := by
      apply PNat.eq
      rw [order_clockTree]
      dsimp [j]
      omega
    let B := (coeffEval A q).range⊔zeroSpace A q
    have k : normTree A (clockTree j.val)∈B :=
      (show (coeffEval A q).range≤B from le_sup_left) ⟨_,coeffEval_single A q j⟩
    have d : normTree A t-normTree A (clockTree j.val)∈B :=
      (show zeroSpace A q≤B from le_sup_right) (normDiff_mem A _ _ horder ht)
    have z : normTree A t∈B := by simpa using B.add_mem d k
    exact (B.smul_mem_iff_of_isUnit (forestFactorial_isUnit ho t (ht.trans pay))).mp z
  · rintro _ ⟨a,rfl⟩
    exact coeffEval_mem_treeSpace A _ a

theorem coeffEval_origin {s:ℕ} {A:Matrix (Fin (s+1)) (Fin (s+1)) R}
    (strict:∀i j,i≤j→A i j=0) (q:ℕ) (a:Fin (q+1)→R) :
    coeffEval A q a 0=a 0 := by
  have h (j:Fin (s+1)) : A 0 j=0 := strict 0 j (Fin.zero_le _)
  have c : nodes A 0=0 := by simp [nodes,Matrix.mulVec,dotProduct,h]
  rw [coeffEval_apply,Fin.sum_univ_succ]
  simp only [normTree_clockTree,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,c]
  simp

end Ring

section Field
variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {b : ι → K} {p : ℕ}

theorem probe_coeffEval_of_quadrature (quad : HasQuadratureOrder p b (nodes A))
    {k q : ℕ} (pay : k+q+1 ≤ p)
    (a:Fin (q+1)→K) :
    probe A b k (coeffEval A q a)=∑ j:Fin (q+1),a j/((k+j.val+1:ℕ):K) := by
  rw [coeffEval_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have paid : k+j.val+1≤p := by
    have hj := j.isLt
    omega
  have h : ((k+j.val+1:ℕ):K) * probe A b k (normTree A (clockTree j.val)) = 1 := by
    simpa only [normTree_clockTree, probe, row_apply, dotProduct, Pi.pow_apply, pow_add,
      mul_assoc] using quad (k+j.val) (Nat.lt_of_succ_le paid)
  have unit : IsUnit ((k+j.val+1:ℕ):K) :=
    RKResearch.HasQuadratureOrder.isUnit (n := k+j.val+1)
      quad (Nat.succ_pos (k+j.val)) paid
  rw [map_smul,smul_eq_mul]
  apply (eq_div_iff unit.ne_zero).mpr
  calc
    _ = a j * (((k+j.val+1:ℕ):K)*probe A b k (normTree A (clockTree j.val))) := by ac_rfl
    _ = _ := by rw [h,mul_one]

theorem probe_coeffEval (ho:HasOrder p A b) {k q:ℕ} (pay:k+q+1≤p)
    (a:Fin (q+1)→K) :
    probe A b k (coeffEval A q a)=∑ j:Fin (q+1),a j/((k+j.val+1:ℕ):K) :=
  probe_coeffEval_of_quadrature ho.hasQuadratureOrder pay a

theorem moments_detect_of_units
    (paidUnit : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) {n d : ℕ} (hd : 0 < d)
    (hn:n≤p+1) (pay:∀i j:Fin n,i.val+j.val+d≤p)
    (a:Fin n→K) (test:∀i:Fin n,(∑j:Fin n,a j/((i.val+j.val+d:ℕ):K))=0) :
    ∀j,a j=0 := by
  have apart (l r:ℕ) (lr:l<r) (hr:r-l≤p) : (l:K)≠(r:K) := by
    have unit := paidUnit (r-l) (by omega) hr
    intro e
    rw [Nat.cast_sub lr.le,e,sub_self] at unit
    exact unit rfl
  have inj : Function.Injective (fun i:Fin n=>(i.val:K)) := by
    intro i j h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with e|e|e
    · exact (apart _ _ e (by omega) h).elim
    · exact e
    · exact (apart _ _ e (by omega) h.symm).elim
  apply cauchy_kernel (fun i:Fin n=>(i.val:K)) (fun j:Fin n=>(j.val:K)+(d:K)) a inj
  · intro i j e; exact inj (add_right_cancel e)
  · intro i j
    have positive : 0 < i.val+j.val+d := by omega
    have un := paidUnit _ positive (pay i j)
    simpa only [Nat.cast_add,add_assoc] using un
  · intro i
    simpa only [Nat.cast_add,add_assoc] using test i

theorem moments_detect (ho:HasOrder p A b) {n d:ℕ} (hd:0<d)
    (hn:n≤p+1) (pay:∀i j:Fin n,i.val+j.val+d≤p)
    (a:Fin n→K) (test:∀i:Fin n,(∑j:Fin n,a j/((i.val+j.val+d:ℕ):K))=0) :
    ∀j,a j=0 :=
  moments_detect_of_units (fun _ hn hp => (ho.natCast_isUnit hn hp).ne_zero) hd hn pay a test

/-- Without an origin coordinate, q+1 paid probes separate the degree-q
clock coefficients from any subspace on which those probes vanish. -/
theorem coeff_separated_of_quadrature_probes
    (quad : HasQuadratureOrder p b (nodes A)) {F : Submodule K (ι → K)}
    {q : ℕ} (momentPay : 2*q+1 ≤ p)
    (defectProbes : ∀ i : Fin (q+1), F ≤ (probe A b i.val).ker)
    (a : Fin (q+1) → K) (mem : coeffEval A q a ∈ F) : a = 0 := by
  ext l
  apply moments_detect_of_units (fun _ hn hp => (quad.isUnit hn hp).ne_zero)
    (d:=1) (by decide) (by omega) (fun i j => by have := i.isLt; have := j.isLt; omega) a _ l
  intro i
  have hz : probe A b i.val (coeffEval A q a) = 0 := defectProbes i mem
  rwa [probe_coeffEval_of_quadrature quad (k:=i.val) (q:=q) (by have := i.isLt; omega)] at hz

private theorem coeff_separated_rectangular (ho : HasOrder p A b) {q j : ℕ}
    (hm : 2*q+1 ≤ p) (hd : q+j+1 ≤ p) (a : Fin (q+1) → K)
    (h : coeffEval A q a ∈ zeroSpace A j) : a = 0 :=
  coeff_separated_of_quadrature_probes ho.hasQuadratureOrder hm
    (fun i => probe_zeroSpace (j:=j) (k:=i.val) ho (by have := i.isLt; omega)) a h

theorem coeff_separated (ho:HasOrder p A b) {q:ℕ} (pay:2*q+1≤p)
    (a:Fin (q+1)→K) (h:coeffEval A q a∈zeroSpace A q) : a=0 :=
  coeff_separated_rectangular ho pay (by simpa only [two_mul] using pay) a h

/-- One origin coordinate and the first q paid probes distinguish the
degree-q clock coefficients from any subspace on which they vanish. -/
theorem coeff_separated_of_anchored_probes
    (quad : HasQuadratureOrder p b (nodes A)) {F : Submodule K (ι → K)}
    {o : ι} {q : ℕ} (momentPay : 2*q ≤ p)
    (clockAt : ∀ a : Fin (q+1) → K, coeffEval A q a o = a 0)
    (defectAt : ∀ v ∈ F, v o = 0)
    (defectProbes : ∀ k : Fin q, F ≤ (probe A b k.val).ker)
    (a : Fin (q+1) → K) (mem : coeffEval A q a ∈ F) : a = 0 := by
  have z : a 0 = 0 := (clockAt a).symm.trans (defectAt _ mem)
  have ev (i : Fin q) :
      (∑ k : Fin q, a k.succ / ((i.val + k.val + 2 : ℕ) : K)) = 0 := by
    have e : probe A b i.val (coeffEval A q a) = 0 := defectProbes i mem
    rw [probe_coeffEval_of_quadrature quad (by have := i.isLt; omega),
      Fin.sum_univ_succ, z, zero_div, zero_add] at e
    simpa only [Fin.val_succ, Nat.add_assoc] using e
  have rest := moments_detect_of_units (fun _ hn hp => (quad.isUnit hn hp).ne_zero)
    (d := 2) (by decide) (by omega) (fun i j => by have := i.isLt; have := j.isLt; omega)
    (fun k : Fin q => a k.succ) ev
  ext i
  exact Fin.cases z rest i

/-- The explicit origin and paid clock moments separate a degree window
from a possibly different homogeneous defect grade. -/
theorem explicit_origin_coeff_separated {s:ℕ} {A:Matrix (Fin (s+1)) (Fin (s+1)) K}
    {b:Fin (s+1)→K} (strict:∀i j,i≤j→A i j=0) (ho:HasOrder p A b)
    {q j:ℕ} (momentPay:2*q≤p) (defectPay:j+q≤p)
    (a:Fin (q+1)→K) (mem:coeffEval A q a∈zeroSpace A j) : a=0 :=
  coeff_separated_of_anchored_probes ho.hasQuadratureOrder momentPay
    (coeffEval_origin strict q) (fun _ hv => origin_zeroSpace strict j hv)
    (fun k => probe_zeroSpace ho (by have := k.isLt; omega)) a mem

/-- The explicit origin saves one row of Cauchy moments at an even
midpoint; all tree and matrix inputs are the native reviewed ones. -/
theorem explicit_coeff_separated {s:ℕ} {A:Matrix (Fin (s+1)) (Fin (s+1)) K}
    {b:Fin (s+1)→K} (strict:∀i j,i≤j→A i j=0) (ho:HasOrder p A b)
    {q:ℕ} (pay:2*q≤p) (a:Fin (q+1)→K) (h:coeffEval A q a∈zeroSpace A q) :
    a=0 := by
  exact explicit_origin_coeff_separated (q := q) (j := q) strict ho pay (by omega) a h

/-- A separated family contributes its entire coefficient dimension
modulo the chosen subspace. -/
theorem finrank_range_sup_eq_of_separation {q : ℕ}
    (E : (Fin (q+1) → K) →ₗ[K] (ι → K)) (F : Submodule K (ι → K))
    (sep : ∀ a, E a ∈ F → a = 0) :
    finrank K ↥(E.range ⊔ F) = q+1+finrank K F := by
  have dis : E.range ⊓ F = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨⟨a,rfl⟩,hf⟩ := Submodule.mem_inf.mp hv
    rw [sep a hf,map_zero]
    exact (⊥ : Submodule K (ι → K)).zero_mem
  have hin : Function.Injective E :=
    (injective_iff_map_eq_zero _).mpr (fun a hz => sep a (hz ▸ F.zero_mem))
  have h := Submodule.finrank_sup_add_finrank_inf_eq E.range F
  rwa [dis,finrank_bot,add_zero,LinearMap.finrank_range_of_inj hin,Module.finrank_fin_fun] at h

theorem treeSpace_rank_eq_of_separation (ho:HasOrder p A b) {q:ℕ} (pay:q+1≤p)
    (sep:∀a,coeffEval A q a∈zeroSpace A q→a=0) :
    finrank K (treeSpace A q)=q+1+finrank K (zeroSpace A q) := by
  rw [treeSpace_coeff_sup ho pay]
  exact finrank_range_sup_eq_of_separation _ _ sep

theorem explicit_midpoint_rank_eq {s:ℕ} {A:Matrix (Fin (s+1)) (Fin (s+1)) K}
    {b:Fin (s+1)→K} (strict:∀i j,i≤j→A i j=0) (ho:HasOrder p A b)
    {q:ℕ} (pay:q+1≤p) (mid:2*q≤p) :
    finrank K (treeSpace A q)=q+1+finrank K (zeroSpace A q) :=
  treeSpace_rank_eq_of_separation ho pay (explicit_coeff_separated strict ho mid)

end Field

section FieldFin
variable {K : Type*} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- Ordinary (unanchored) clock separation at possibly unequal grades. -/
theorem coeff_defect_separated_paid (ho : HasOrder p A b) {q j : ℕ}
    (hm : 2*q+1 ≤ p) (hd : q+j+1 ≤ p) (a : Fin (q+1) → K)
    (h : coeffEval A q a ∈ zeroSpace A j) : a = 0 :=
  coeff_separated_rectangular ho hm hd a h

end FieldFin
end RKResearch.Certified.Graded
