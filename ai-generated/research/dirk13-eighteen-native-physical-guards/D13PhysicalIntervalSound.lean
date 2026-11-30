module

public import D13DensitySites
public import D13PhysicalIntervalsAudit
public import Mathlib.Data.List.Forall2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace D13RationalRoot.PhysicalIntervals

open Polynomial RKResearch.Certified.Graded.DIRK13Density
open scoped Polynomial Matrix

noncomputable section

def realOps : Ops ℝ :=
  ⟨fun a k => (a:ℝ) / ((k+1:ℕ):ℝ), (·+·), (-·), (·*·)⟩

@[simp] theorem realQ (a : Int) (k : Nat) :
    realOps.q a k = (a:ℝ) / ((k+1:ℕ):ℝ) := rfl
@[simp] theorem realAdd (a b : ℝ) : realOps.add a b = a+b := rfl
@[simp] theorem realNeg (a : ℝ) : realOps.neg a = -a := rfl
@[simp] theorem realMul (a b : ℝ) : realOps.mul a b = a*b := rfl
@[simp] theorem realSub (a b : ℝ) : sub realOps a b = a-b := by
  simp [sub,sub_eq_add_neg]
@[simp] theorem realSq (a : ℝ) : sq realOps a = a*a := rfl

theorem q_bound (a : Int) (k : Nat) : (boxOps.q a k).bound (realOps.q a k) :=
  Box.bound_rat a _ (Nat.succ_pos k)

theorem sub_bound {a b : Box} {x y : ℝ} (A : a.bound x) (B : b.bound y) :
    (sub boxOps a b).bound (sub realOps x y) :=
  Box.bound_add A (Box.bound_neg B)

theorem map_bound {α : Type} {f : α→Box} {g : α→ℝ} (G : ∀ i,(f i).bound (g i))
    (l : List α) : List.Forall₂ Box.bound (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a t ih => exact .cons (G a) ih

theorem horner_bound {a : Box} {x : ℝ} (h : a.bound x)
    {l : List Box} {p : List ℝ} (S : List.Forall₂ Box.bound l p) :
    (horner boxOps a l).bound (horner realOps x p) := by
  induction S with
  | nil => exact q_bound 0 0
  | cons hh _ ih => exact Box.bound_add hh (Box.bound_mul h ih)

theorem grow_bound {a b : Box} {x y : ℝ} (ha : a.bound x) (hb : b.bound y)
    {l : List Box} {p : List ℝ} (S : List.Forall₂ Box.bound l p) :
    List.Forall₂ Box.bound (grow boxOps a b l) (grow realOps x y p) := by
  induction S generalizing b y with
  | nil => exact .cons hb .nil
  | cons hh _ ih => exact .cons (sub_bound hb (Box.bound_mul ha hh)) (ih hh)

theorem coeffs_bound {l : List Box} {p : List ℝ} (S : List.Forall₂ Box.bound l p) :
    List.Forall₂ Box.bound (coeffs boxOps l) (coeffs realOps p) := by
  induction S with
  | nil => exact .cons (q_bound 1 0) .nil
  | cons hh _ ih => exact grow_bound hh (q_bound 0 0) ih

theorem mass_bound (k : Nat) {l : List Box} {p : List ℝ} (S : List.Forall₂ Box.bound l p) :
    (mass boxOps k l).bound (mass realOps k p) := by
  induction S generalizing k with
  | nil => exact q_bound 0 0
  | cons hh _ ih => exact Box.bound_add (Box.bound_mul (q_bound 1 k) hh) (ih (k+1))

theorem prod_bound {l : List Box} {p : List ℝ} (S : List.Forall₂ Box.bound l p) :
    (l.foldr Box.mul oneB).bound p.prod := by
  induction S with
  | nil =>
    change oneB.bound 1
    have e : boxOps.q 1 0=oneB := by decide +kernel
    simpa only [e,realQ,Int.cast_one,Nat.zero_add,Nat.cast_one,div_one] using q_bound 1 0
  | cons hh _ ih => exact Box.bound_mul hh ih

def polyList : List ℝ → P
  | [] => 0
  | a :: p => C a+X*polyList p

theorem poly_grow (x c : ℝ) (p : List ℝ) :
    polyList (grow realOps x c p)=C c+(X-C x)*polyList p := by
  induction p generalizing c with
  | nil => simp [grow,polyList]
  | cons a p ih =>
    rw [grow,polyList,ih]
    simp only [realSub,realMul,polyList,map_sub,map_mul]
    ring

theorem poly_coeffs (z : List ℝ) :
    polyList (coeffs realOps z)=(z.map (fun x=>X-C x)).prod := by
  induction z with
  | nil => norm_num [coeffs,polyList]
  | cons a p ih => simp [coeffs,poly_grow,ih]

theorem poly_horner (x : ℝ) (p : List ℝ) :
    horner realOps x p=(polyList p).eval x := by
  induction p with
  | nil => norm_num [horner,polyList]
  | cons a p ih => simp [horner,polyList,ih]

theorem poly_mass (k : Nat) (p : List ℝ) :
    mass realOps k p=integral01 (X^k*polyList p) := by
  induction p generalizing k with
  | nil => norm_num [polyList,mass]
  | cons a p ih =>
    simp only [mass,polyList,realAdd,realMul,realQ,Int.cast_one,one_div,mul_add,map_add]
    rw [mul_comm (X^k) (C a),C_mul_X_pow_eq_monomial,integral01_monomial,←mul_assoc,←pow_succ,←ih]

theorem del_nodes (i : Fin n) : (del i).toFinset=(Finset.univ : Finset (Fin n)).erase i := by
  ext j
  simp only [del,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    Finset.mem_erase,Finset.mem_univ,and_true]

private theorem del_nodup (i : Fin n) : (del i).Nodup :=
  (List.nodup_finRange n).filter _

private theorem del_prod {K : Type} [CommMonoid K] (i : Fin n) (f : Fin n→K) :
    ((del i).map f).prod=∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, f j := by
  rw [←List.prod_toFinset f (del_nodup i),del_nodes]

def cofactor (t : Fin n→ℝ) (i : Fin n) : ℝ :=
  integral01 (Lagrange.nodal (Finset.univ.erase i) t)

def difference (t : Fin n→ℝ) (i : Fin n) : ℝ :=
  (Lagrange.nodal (Finset.univ.erase i) t).eval (t i)

theorem cof_real (t : Fin n→ℝ) (i : Fin n) : cof realOps t i=cofactor t i := by
  rw [cof,poly_mass,pow_zero,one_mul,poly_coeffs,List.map_map]
  simpa [cofactor,Lagrange.nodal_eq,Function.comp_def] using
    congrArg integral01 (del_prod i (fun j=>X-C (t j)))

theorem diff_real (t : Fin n→ℝ) (i : Fin n) : diffProd realOps t i=difference t i := by
  rw [difference,Lagrange.eval_nodal,←del_prod]
  simp only [diffProd,realSub,realQ,Int.cast_one,Nat.zero_add,Nat.cast_one,div_one,
    List.prod_eq_foldr]
  rfl

theorem card_as_cofactor (t : Fin n→ℝ) (i : Fin n) :
    cardWeight t i=cofactor t i/difference t i := by
  simp only [cardWeight,Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
    ←Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i),
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv,←smul_eq_C_mul,map_smul,smul_eq_mul,
    cofactor,difference]
  ring

def realSide (s : Bool) (v : ℝ) : Prop := if s then 0<v else v<0

theorem side_sound {s : Bool} {b : Box} {v : ℝ} (sg : side s b) (B : b.bound v) :
    realSide s v := by
  cases s
  · exact boxStrictNeg sg B
  · exact boxStrictPos sg B

theorem side_nonzero {s : Bool} {v : ℝ} (S : realSide s v) : v≠0 := by
  cases s
  · exact (show v<0 from S).ne
  · exact (show 0<v from S).ne'

theorem box_apart_ne {b : Box} {v : ℝ} (sg : boxApart b = true) (B : b.bound v) : v≠0 := by
  have T : excludesZero b := of_decide_eq_true sg
  rcases T with hn|hp
  · exact (boxStrictNeg hn B).ne
  · exact (boxStrictPos hp B).ne'

end
end D13RationalRoot.PhysicalIntervals
