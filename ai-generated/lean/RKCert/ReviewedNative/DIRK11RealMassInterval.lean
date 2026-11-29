module

public import RKCert.ReviewedNative.DIRK11RealPhysicalTableau
public import RKCert.ReviewedNative.DIRK11RealIntervals

@[expose] public section

/-! A kernel-driven real enclosure evaluator for the two literal
Vandermonde cardinal formulas. Its expression tree is shared by
the exact real interpretation and the rounded rational interpreter. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval

open Polynomial
open Jacobi
open scoped Polynomial BigOperators

abbrev QB := RealInterval.Box

inductive E where
  | c : ℚ→E
  | r : Nat→E
  | a : E→E→E
  | m : E→E→E
  | n : E→E
  | i : E→E

instance (k : ℕ) : OfNat E k := ⟨E.c k⟩
instance : Add E := ⟨E.a⟩
instance : Mul E := ⟨E.m⟩
instance : Neg E := ⟨E.n⟩
instance : Sub E := ⟨fun x y => x+(-y)⟩
instance : Div E := ⟨fun x y => x*E.i y⟩
instance : Pow E ℕ := ⟨fun x k => Nat.rec (1:E) (fun _ y => y*x) k⟩

noncomputable def real (v : Nat→ℝ) : E→ℝ
  | .c x => x
  | .r k => v k
  | .a x y => real v x+real v y
  | .m x y => real v x*real v y
  | .n x => -(real v x)
  | .i x => (real v x)⁻¹

def enclosure (v : Nat→Option QB) : E→Option QB
  | .c x => some (RealInterval.Box.singleton x).round
  | .r k => v k
  | .a x y => RealInterval.Lift₂ RealInterval.Box.add (enclosure v x) (enclosure v y)
  | .m x y => RealInterval.Lift₂ RealInterval.Box.mul (enclosure v x) (enclosure v y)
  | .n x => (enclosure v x).map RealInterval.Box.neg
  | .i x => RealInterval.Inv (enclosure v x)

theorem sound (v : Nat→ℝ) (b : Nat→Option QB)
    (h : ∀ k, RealInterval.Covers (b k) (v k)) (e : E) :
    RealInterval.Covers (enclosure b e) (real v e) := by
  induction e with
  | c q => exact RealInterval.Box.round_mem (RealInterval.Box.singleton_mem q)
  | r k => exact h k
  | i x ih => exact RealInterval.inv_sound ih
  | n x ih =>
    cases ex : enclosure b x with
    | none => simp [enclosure,ex,RealInterval.Covers]
    | some p =>
      rw [ex] at ih
      simpa only [enclosure,real,ex,Option.map_some,RealInterval.Covers] using RealInterval.Box.neg_mem ih
  | a x y hx hy =>
    cases ex : enclosure b x <;> cases ey : enclosure b y <;>
      simp [enclosure,real,RealInterval.Covers,RealInterval.Lift₂,ex,ey]
    rw [ex] at hx
    rw [ey] at hy
    exact RealInterval.Box.add_mem hx hy
  | m x y hx hy =>
    cases ex : enclosure b x <;> cases ey : enclosure b y <;>
      simp [enclosure,real,RealInterval.Covers,RealInterval.Lift₂,ex,ey]
    rw [ex] at hx
    rw [ey] at hy
    exact RealInterval.Box.mul_mem hx hy

def live (e : Option QB) : Bool :=
  match e with
  | none => false
  | some q => decide q.regular

theorem nonzero (v : Nat→ℝ) (b : Nat→Option QB)
    (h : ∀ k, RealInterval.Covers (b k) (v k)) (e : E) (hl : live (enclosure b e)=true) :
    real v e≠0 := by
  have hs := sound v b h e
  cases eq : enclosure b e with
  | none => simp [eq,live] at hl
  | some q =>
    have g : q.regular := by simpa [eq,live] using hl
    rw [eq] at hs
    exact RealInterval.Box.ne_zero_of_regular hs g

@[simp] theorem r_c (v : Nat→ℝ) (q : ℚ) : real v (.c q)=(q:ℝ) := rfl
@[simp] theorem r_r (v : Nat→ℝ) (k : ℕ) : real v (.r k)=v k := rfl
@[simp] theorem r_num (v : Nat→ℝ) (k : ℕ) : real v (OfNat.ofNat k:E)=(k:ℝ) := by
  change ((k:ℚ):ℝ) = _
  simp
@[simp] theorem r_zero (v : Nat→ℝ) : real v (0:E)=0 := by
  simpa only [Nat.cast_zero] using r_num v 0
@[simp] theorem r_one (v : Nat→ℝ) : real v (1:E)=1 := by
  simpa only [Nat.cast_one] using r_num v 1
@[simp] theorem r_a (v : Nat→ℝ) (x y : E) : real v (x+y)=real v x+real v y := rfl
@[simp] theorem r_m (v : Nat→ℝ) (x y : E) : real v (x*y)=real v x*real v y := rfl
@[simp] theorem r_n (v : Nat→ℝ) (x : E) : real v (-x)=-(real v x) := rfl
@[simp] theorem r_s (v : Nat→ℝ) (x y : E) : real v (x-y)=real v x-real v y := by
  change real v (.a x (.n y))=_
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem r_d (v : Nat→ℝ) (x y : E) : real v (x/y)=real v x/real v y := by
  change real v x*(real v y)⁻¹=_
  rw [div_eq_mul_inv]
@[simp] theorem r_pow (v : Nat→ℝ) (x : E) (k : ℕ) : real v (x^k)=real v x^k := by
  induction k with
  | zero => change real v (1:E)=_; simp
  | succ k ih => change real v (x^k*x)=_; rw [r_m,ih,pow_succ]

def sumL (x : List E) : E := x.foldr (·+·) 0
def prodL (x : List E) : E := x.foldr (·*·) 1
def sumF {n : ℕ} (x : Fin n→E) : E := sumL (List.ofFn x)
def prodF {n : ℕ} (x : Fin n→E) : E := prodL (List.ofFn x)

@[simp] theorem sumL_eval (v : Nat→ℝ) (x : List E) :
    real v (sumL x)=(x.map (real v)).sum := by
  induction x <;> simp_all [sumL]
@[simp] theorem prodL_eval (v : Nat→ℝ) (x : List E) :
    real v (prodL x)=(x.map (real v)).prod := by
  induction x <;> simp_all [prodL]
@[simp] theorem sumF_eval (v : Nat→ℝ) {n : ℕ} (x : Fin n→E) :
    real v (sumF x)=∑ i,real v (x i) := by simp [sumF,List.sum_ofFn]
@[simp] theorem prodF_eval (v : Nat→ℝ) {n : ℕ} (x : Fin n→E) :
    real v (prodF x)=∏ i,real v (x i) := by simp [prodF,List.prod_ofFn]

noncomputable def polyList (v : Nat→ℝ) (l : List E) : ℝ[X] := (l.map fun x => X-C (real v x)).prod

def coeffT : List E→Nat→E
  | [],k => if k=0 then 1 else 0
  | x::xs,0 => -x*coeffT xs 0
  | x::xs,k+1 => coeffT xs k-x*coeffT xs (k+1)

theorem coeffT_eval (v : Nat→ℝ) (l : List E) (k : ℕ) :
    real v (coeffT l k)=(polyList v l).coeff k := by
  induction l generalizing k with
  | nil => cases k <;> simp [coeffT,polyList,coeff_one]
  | cons x xs ih =>
    cases k with
    | zero => simp [coeffT,polyList,sub_mul,ih,neg_mul]
    | succ k => simp [coeffT,polyList,sub_mul,coeff_C_mul,coeff_X_mul,ih]

theorem polyList_deg (v : Nat→ℝ) (l : List E) : (polyList v l).natDegree≤l.length := by
  induction l with
  | nil => simp [polyList]
  | cons x xs ih =>
    have d : (X-C (real v x):ℝ[X]).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_mul_le.trans (by
      change (X-C (real v x):ℝ[X]).natDegree+(polyList v xs).natDegree≤xs.length+1
      omega)

def integT (l : List E) : E :=
  sumF fun k : Fin (l.length+1) => coeffT l k.val/(E.c ((k.val+1:ℕ):ℚ))

theorem integT_eval (v : Nat→ℝ) (l : List E) :
    real v (integT l)=integral01 (polyList v l) := by
  rw [integT,sumF_eval]
  let Q := polyList v l
  have eq : Q=∑ i : Fin (l.length+1), C (Q.coeff i.val)*X^i.val :=
    (Q.as_sum_range_C_mul_X_pow' (n:=l.length+1) (Nat.lt_succ_of_le (polyList_deg v l))).trans
      (Fin.sum_univ_eq_sum_range (fun i => C (Q.coeff i)*X^i) (l.length+1)).symm
  have e := congrArg (fun P : ℝ[X] => integral01 P) eq
  simp only [map_sum] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  rw [r_d,coeffT_eval,←smul_eq_C_mul,map_smul,integral01_pow,smul_eq_mul,r_c]
  push_cast
  rw [div_eq_mul_inv]

theorem prod_erase {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n+1)→M) (i : Fin (n+1)) :
    (∏ j ∈ Finset.univ.erase i,f j)=∏ j : Fin n, f (i.succAbove j) := by
  have e : Finset.univ.erase i=Finset.univ.image i.succAbove := by
    rw [Fin.image_succAbove_univ]
    ext j
    simp
  rw [e,Finset.prod_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]

def cardTerm {n : ℕ} (f : Fin (n+1)→E) (i : Fin (n+1)) (u : E) : E :=
  (prodF fun j : Fin n => u-f (i.succAbove j))/(prodF fun j : Fin n => f i-f (i.succAbove j))

theorem cardTerm_eval (v : Nat→ℝ) {n : ℕ} (f : Fin (n+1)→E) (i : Fin (n+1)) (u : E) :
    real v (cardTerm f i u)=(Lagrange.basis Finset.univ (real v ∘ f) i).eval (real v u) := by
  unfold cardTerm Lagrange.basis Lagrange.basisDivisor
  simp only [r_d,prodF_eval,r_s,eval_prod,eval_mul,eval_C,eval_sub,eval_X,Function.comp_apply]
  rw [prod_erase,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv,mul_comm]

def weightTerm (f : Fin 7→E) (i : Fin 7) : E :=
  (integT (List.ofFn (fun j : Fin 6 => f (i.succAbove j))))/
    (prodF fun j : Fin 6 => f i-f (i.succAbove j))

theorem weightTerm_eval (v : Nat→ℝ) (f : Fin 7→E) (i : Fin 7) :
    real v (weightTerm f i)=cardinalMass (real v∘f) integral01 i := by
  unfold weightTerm cardinalMass Lagrange.basis Lagrange.basisDivisor
  simp only [r_d,integT_eval,prodF_eval,r_s,Function.comp_apply]
  rw [prod_erase,Finset.prod_mul_distrib,←map_prod,Finset.prod_inv_distrib,←smul_eq_C_mul,map_smul]
  have h : polyList v (List.ofFn fun j : Fin 6 => f (i.succAbove j))=
      ∏ j : Fin 6, (X-C (real v (f (i.succAbove j)))) := by
    unfold polyList
    rw [List.map_ofFn,List.prod_ofFn]
    simp only [Function.comp_apply]
  rw [h,div_eq_mul_inv,smul_eq_mul,mul_comm]

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval.nonzero
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval.weightTerm_eval
