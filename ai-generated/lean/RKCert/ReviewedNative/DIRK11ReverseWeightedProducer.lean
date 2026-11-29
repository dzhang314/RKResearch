module

public import RKCert.ReviewedNative.DIRK11PhysicalScale
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-! Finite realization of the weighted part of the thirteen-stage
reverse operator. The first three rows successively calibrate a
constant, a linear, and a quadratic correction; the remaining rows
are one four-tap moment solve. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13

open Polynomial
open scoped Polynomial Matrix BigOperators

abbrev Stage := Fin 13
abbrev Vec := Stage→ℝ

noncomputable def dot (v u : Vec) := ∑ i, v i*u i
noncomputable def power (w x : Vec) (k : ℕ) : Vec := fun i => w i*x i^k
noncomputable def unit (i : Stage) (r : ℝ) : Vec := fun j => if j=i then r else 0

theorem dot_add (a b c : Vec) : dot (a+b) c=dot a c+dot b c := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_unit (i : Stage) (r : ℝ) (v : Vec) : dot (unit i r) v=r*v i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ h
    simp [unit,h]
  · simp

theorem mat_dot (N : Matrix Stage Stage ℝ) (i : Stage) (v : Vec) :
    mat N v i=dot (N i) v := rfl

theorem power_vec (w x : Vec) (k : ℕ) : power w x k=w*x^k := by ext i; rfl

/-- Sum over the selected slots, with zero contributions elsewhere. -/
theorem dot_place {n : ℕ} (s : Fin n↪Stage) (a : Fin n→ℝ) (v : Vec) :
    dot (place s a) v=∑ j, a j*v (s j) := by
  classical
  unfold dot
  calc
    _ = ∑ i ∈ Finset.univ.map s, place s a i*v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [place_off s a i (fun ⟨j,hj⟩ => hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)),zero_mul]
    _ = _ := by simp only [Finset.sum_map,place_on]

/-- Normalize a square solve by the indicated masses and clock power.
With shift zero this is the unweighted ghost solve; shift one is the
weighted solve on nonzero ordinary clock sites. -/
noncomputable def taps {n : ℕ} (s : Fin n↪Stage) (w x : Vec) (d : ℕ) (v : Fin n→ℝ) : Vec :=
  place s (fun i => solveMoments (x∘s) v i/(w (s i)*x (s i)^d))

theorem taps_spec {n : ℕ} (s : Fin n↪Stage) (w x : Vec) (d : ℕ) (v : Fin n→ℝ)
    (inj : Function.Injective (x∘s)) (nd : ∀ i, w (s i)*x (s i)^d≠0) (k : Fin n) :
    dot (taps s w x d v) (power w x ((k:ℕ)+d))=v k := by
  rw [taps,dot_place]
  calc
    _ = ∑ j, solveMoments (x∘s) v j*(x (s j))^(k:ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      change (solveMoments (x∘s) v j/(w (s j)*x (s j)^d))*(w (s j)*x (s j)^((k:ℕ)+d))=_
      rw [pow_add]
      calc
        _ = ((solveMoments (x∘s) v j/(w (s j)*x (s j)^d))*(w (s j)*x (s j)^d))*x (s j)^(k:ℕ) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (nd j)]
    _ = _ := solveMoments_spec (x∘s) v inj k

theorem taps_off {n : ℕ} (s : Fin n↪Stage) (w x : Vec) (d : ℕ) (v : Fin n→ℝ)
    (j : Stage) (hj : j∉Set.range s) : taps s w x d v j=0 :=
  place_off _ _ _ hj

def ord (n : ℕ) (h : n≤4) : Fin n↪Stage :=
  ⟨fun i => ⟨i.val+1,by have := i.isLt; omega⟩,
    fun i j e => Fin.ext (by have e' := congrArg Fin.val e; change i.val+1=j.val+1 at e'; omega)⟩

@[simp] theorem ord_val {n : ℕ} (h : n≤4) (i : Fin n) : (ord n h i).val=i.val+1 := rfl

private theorem ord_missing {n : ℕ} (h : n≤4) (j : Stage) (e : j.val=0 ∨ n<j.val) :
    j∉Set.range (ord n h) := by
  rintro ⟨i,rfl⟩
  simp only [ord_val] at e
  have := i.isLt
  omega

structure WeightedChart where
  x : Vec
  b : Vec
  g : Vec
  aTap : Vec
  origin0 : x 0=0
  g0 : g 0=0
  b0 : b 0≠0
  earlyG : ∀ i : Fin 3, g (ord 3 (by decide) i)≠0
  ordinaryB : ∀ i : Fin 4, b (ord 4 (by decide) i)≠0
  ordinaryX : ∀ i : Fin 4, x (ord 4 (by decide) i)≠0
  ordinaryGap : Function.Injective (x∘ord 4 (by decide))
  tapEarly : ∀ i : Stage, i.val<8 → aTap i=0

namespace WeightedChart
variable (C : WeightedChart)

private theorem inj (n : ℕ) (h : n≤4) : Function.Injective (C.x∘ord n h) := by
  intro i j e
  let i' : Fin 4 := ⟨i.val,i.isLt.trans_le h⟩
  let j' : Fin 4 := ⟨j.val,j.isLt.trans_le h⟩
  have f : (C.x∘ord 4 (by decide)) i'=(C.x∘ord 4 (by decide)) j' := e
  exact Fin.ext (congrArg (fun j : Fin 4 => j.val) (C.ordinaryGap f))

private theorem live (n : ℕ) (h : n≤4) (i : Fin n) :
    C.b (ord n h i)*C.x (ord n h i)^1≠0 := by
  let i' : Fin 4 := ⟨i.val,i.isLt.trans_le h⟩
  rw [pow_one]
  exact mul_ne_zero (C.ordinaryB i') (C.ordinaryX i')

noncomputable def moment (i : Stage) (k : ℕ) :=
  (((k+1:ℕ):ℝ)⁻¹)*(C.b i*C.x i^(k+1))

noncomputable def weightRow {n : ℕ} (h : n≤4) (v : Fin n→ℝ) :=
  taps (ord n h) C.b C.x 1 v

theorem weightRow_spec {n : ℕ} (h : n≤4) (v : Fin n→ℝ) (k : Fin n) :
    dot (C.weightRow h v) (power C.b C.x ((k:ℕ)+1))=v k :=
  taps_spec _ _ _ _ _ (C.inj n h) (C.live n h) k

noncomputable def n1 : Vec :=
  C.weightRow (n:=1) (by decide) ![C.moment 1 1]

noncomputable def residual (i : Stage) (v : Vec) (k : ℕ) :=
  (dot v (power C.b C.x k)-C.moment i k)/C.g i

theorem residual_pay (i : Stage) (v : Vec) (k : ℕ) (g : C.g i≠0) :
    dot v (power C.b C.x k)=C.moment i k+C.g i*C.residual i v k := by
  unfold residual
  rw [mul_comm (C.g i),div_mul_cancel₀ _ g]
  ring

noncomputable def α := C.residual 1 C.n1 2

noncomputable def n2 : Vec :=
  C.weightRow (n:=2) (by decide) ![C.moment 2 1,C.moment 2 2+C.g 2*C.α]

noncomputable def fit {n : ℕ} (h : n≤4) (v : Fin n→ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (C.x∘ord n h) v

theorem fit_eval {n : ℕ} (h : n≤4) (v : Fin n→ℝ) (i : Fin n) :
    (C.fit h v).eval (C.x (ord n h i))=v i :=
  Lagrange.eval_interpolate_at_node _ (C.inj n h).injOn (Finset.mem_univ _)

theorem fit_cap {n : ℕ} (h : n≤4) (v : Fin n→ℝ) : (C.fit h v).natDegree≤n-1 := by
  apply natDegree_le_of_degree_le
  simpa only [fit,Finset.card_univ,Fintype.card_fin] using
    (Lagrange.degree_interpolate_le (s:=Finset.univ) (r:=v) (C.inj n h).injOn)

noncomputable def φ := C.fit (n:=2) (by decide) ![C.residual 1 C.n1 3,C.residual 2 C.n2 3]

noncomputable def n3 : Vec :=
  C.weightRow (n:=3) (by decide) ![
    C.moment 3 1,C.moment 3 2+C.g 3*C.α,C.moment 3 3+C.g 3*C.φ.eval (C.x 3)]

noncomputable def ψ := C.fit (n:=3) (by decide) ![
  C.residual 1 C.n1 4,C.residual 2 C.n2 4,C.residual 3 C.n3 4]

noncomputable def err : Fin 4→ℝ[X] := ![0,Polynomial.C C.α,C.φ,C.ψ]

noncomputable def target (i : Stage) (k : Fin 4) :=
  C.moment i ((k:ℕ)+1)+C.g i*(C.err k).eval (C.x i)

noncomputable def late (i : Stage) : Vec :=
  C.weightRow (n:=4) (by decide) (fun k =>
    C.target i k-C.aTap i*(power C.b C.x ((k:ℕ)+1)) 8)+unit 8 (C.aTap i)

noncomputable def raw (i : Stage) : Vec :=
  if i=0 then 0 else if i=1 then C.n1 else if i=2 then C.n2 else if i=3 then C.n3 else C.late i

theorem raw_late (i : Stage) (h : 4 ≤ i.val) : C.raw i=C.late i := by
  unfold raw
  have e (j : Stage) (jv : j.val<4) : i≠j := fun hj => by rw [hj] at h; omega
  rw [ite_eq_right (e 0 (by decide)),ite_eq_right (e 1 (by decide)),ite_eq_right (e 2 (by decide)),ite_eq_right (e 3 (by decide))]

private theorem raw_spec (i : Stage) (k : Fin 4) :
    dot (C.raw i) (power C.b C.x ((k:ℕ)+1))=C.target i k := by
  by_cases hi : 4 ≤ i.val
  · rw [C.raw_late i hi,late,dot_add,dot_unit,C.weightRow_spec]
    ring
  have small : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases this with h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have R1 : C.g 1≠0 := C.earlyG 0
  have R2 : C.g 2≠0 := C.earlyG 1
  have R3 : C.g 3≠0 := C.earlyG 2
  have ep1 : C.φ.eval (C.x 1)=C.residual 1 C.n1 3 := C.fit_eval _ _ (0:Fin 2)
  have ep2 : C.φ.eval (C.x 2)=C.residual 2 C.n2 3 := C.fit_eval _ _ (1:Fin 2)
  have eq1 : C.ψ.eval (C.x 1)=C.residual 1 C.n1 4 := C.fit_eval _ _ (0:Fin 3)
  have eq2 : C.ψ.eval (C.x 2)=C.residual 2 C.n2 4 := C.fit_eval _ _ (1:Fin 3)
  have eq3 : C.ψ.eval (C.x 3)=C.residual 3 C.n3 4 := C.fit_eval _ _ (2:Fin 3)
  rcases small with h|h|h|h <;> subst i
  · simp [raw,dot,target,moment,C.g0,C.origin0]
  · simp only [raw,show (1:Stage)≠0 by decide,ite_false,ite_true]
    fin_cases k <;> simp only [target,err,Matrix.cons_val_zero',Matrix.cons_val_succ',eval_zero,eval_C,
      mul_zero,add_zero,ep1,eq1]
    · exact C.weightRow_spec _ _ (0:Fin 1)
    · exact C.residual_pay _ _ _ R1
    · exact C.residual_pay _ _ _ R1
    · exact C.residual_pay _ _ _ R1
  · simp only [raw,show (2:Stage)≠0 by decide,show (2:Stage)≠1 by decide,ite_false,ite_true]
    fin_cases k <;> simp only [target,err,Matrix.cons_val_zero',Matrix.cons_val_succ',eval_zero,eval_C,
      mul_zero,add_zero,ep2,eq2]
    · exact C.weightRow_spec _ _ (0:Fin 2)
    · exact C.weightRow_spec _ _ (1:Fin 2)
    · exact C.residual_pay _ _ _ R2
    · exact C.residual_pay _ _ _ R2
  · simp only [raw,show (3:Stage)≠0 by decide,show (3:Stage)≠1 by decide,show (3:Stage)≠2 by decide,
      ite_false,ite_true]
    fin_cases k <;> simp only [target,err,Matrix.cons_val_zero',Matrix.cons_val_succ',eval_zero,eval_C,
      mul_zero,add_zero,eq3]
    · exact C.weightRow_spec _ _ (0:Fin 3)
    · exact C.weightRow_spec _ _ (1:Fin 3)
    · exact C.weightRow_spec _ _ (2:Fin 3)
    · exact C.residual_pay _ _ _ R3

/-- Add only the stage-0 tap to complete the zeroth weighted read. -/
noncomputable def skeleton : Matrix Stage Stage ℝ :=
  fun i => C.raw i+unit 0 ((C.moment i 0-dot (C.raw i) (power C.b C.x 0))/C.b 0)

private theorem err_cap (j : Fin 4) : (C.err j).natDegree≤j.val-1 := by
  fin_cases j
  · change (0:ℝ[X]).natDegree≤0; simp
  · change (Polynomial.C C.α).natDegree≤0; simp
  · exact C.fit_cap (n:=2) _ _
  · exact C.fit_cap (n:=3) _ _

theorem skeleton_spec (k : ℕ) (hk : k≤4) :
    ∃ F : ℝ[X], (k<2→F=0) ∧ F.natDegree≤k-2 ∧
      ∀ i, mat C.skeleton (C.b*C.x^k) i=C.moment i k+C.g i*F.eval (C.x i) := by
  by_cases h0 : k=0
  · subst k
    refine ⟨0,fun _ => rfl,by simp,?_⟩
    intro i
    rw [←power_vec,mat_dot]
    simp only [skeleton,dot_add,dot_unit,power,pow_zero,mul_one,eval_zero,mul_zero,add_zero]
    rw [div_mul_cancel₀ _ C.b0]
    simp
  let j : Fin 4 := ⟨k-1,by omega⟩
  have jv : (j:ℕ)+1=k := by dsimp [j]; omega
  have f : k<2→C.err j=0 := by
    intro h
    have e : j=0 := Fin.ext (by dsimp [j]; omega)
    rw [e]
    rfl
  have fd : (C.err j).natDegree≤k-2 := (C.err_cap j).trans (by omega)
  refine ⟨C.err j,f,fd,?_⟩
  intro i
  rw [←power_vec,mat_dot]
  simp only [skeleton,dot_add,dot_unit,power,C.origin0,zero_pow h0,mul_zero,add_zero]
  have e := C.raw_spec i j
  unfold target at e
  rw [jv] at e
  exact e

private theorem row_off {n : ℕ} (h : n≤4) (v : Fin n→ℝ) (j : Stage)
    (e : j.val=0 ∨ n<j.val) : C.weightRow h v j=0 :=
  taps_off _ _ _ _ _ _ (ord_missing h j e)

theorem skeleton_off (i j : Stage) (j0 : j≠0) (j4 : 4<j.val) (j8 : j≠8) :
    C.skeleton i j=0 := by
  have o (n : ℕ) (h : n≤4) (v : Fin n→ℝ) : C.weightRow h v j=0 :=
    C.row_off h v j (Or.inr (h.trans_lt j4))
  simp only [skeleton,Pi.add_apply,unit,ite_eq_right j0,add_zero,raw]
  split_ifs <;> simp [n1,n2,n3,late,unit,j8,o]

theorem skeleton_at_a (i : Stage) : C.skeleton i 8=C.aTap i := by
  have o (n : ℕ) (h : n≤4) (v : Fin n→ℝ) : C.weightRow h v 8=0 :=
    C.row_off h v 8 (Or.inr (h.trans_lt (by decide)))
  have h0 := C.tapEarly 0 (by decide)
  have h1 := C.tapEarly 1 (by decide)
  have h2 := C.tapEarly 2 (by decide)
  have h3 := C.tapEarly 3 (by decide)
  by_cases hi : 4 ≤ i.val
  · simp [skeleton,C.raw_late i hi,late,unit,show (8:Stage)≠0 by decide,o]
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases this with h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases hs with h|h|h|h <;> subst i
  all_goals simp [skeleton,raw,n1,n2,n3,unit,o,h0,h1,h2,h3,show (8:Stage)≠0 by decide]

/-- The sparse weighted skeleton is already lower triangular in
the reverse indexing. No unsigned ordinary diagonal is assumed. -/
theorem skeleton_lower : C.skeleton.IsLowerTriangular := by
  intro i j hj
  have h : i.val<j.val := hj
  have j0 : j≠0 := fun e => by rw [e] at h; omega
  unfold skeleton
  simp only [Pi.add_apply,unit,ite_eq_right j0,add_zero]
  by_cases hi : 4 ≤ i.val
  · rw [C.raw_late i hi,late,Pi.add_apply,C.row_off _ _ _ (Or.inr (hi.trans_lt h)),zero_add]
    unfold unit
    by_cases e : j=8
    · subst j
      rw [ite_eq_left rfl,C.tapEarly i h]
    · exact ite_eq_right e
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases this with h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases hs with e|e|e|e <;> subst i
  · simp [raw]
  · simpa [raw,n1] using C.row_off (n:=1) (by decide) _ j (Or.inr h)
  · simpa [raw,n2] using C.row_off (n:=2) (by decide) _ j (Or.inr h)
  · simpa [raw,n3] using C.row_off (n:=3) (by decide) _ j (Or.inr h)

end WeightedChart
end RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13.WeightedChart.skeleton_spec
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13.WeightedChart.skeleton_lower
