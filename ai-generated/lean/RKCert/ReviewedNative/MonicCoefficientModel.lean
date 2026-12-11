module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

@[expose] public section

/-! A computational coefficient-vector model of a monic quotient.
Multiplication is Horner accumulation with a one-step monic shift,
never a polynomial quotient choice. Its ring laws and maps are
proved by injective interpretation in stock AdjoinRoot. Thus a
finite-vector product-to-one is a unit certificate even for a
reducible or nonreduced quotient. -/
namespace RKResearch.Certified.MonicCoefficientModel
open Polynomial
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def coefficientPoly {d : ℕ} (a : Fin d→R) : R[X] :=
  ∑ i,C (a i)*X^(i.val)

noncomputable def modulus {n : ℕ} (m : Fin (n+1)→R) : R[X] :=
  X^(n+1)-coefficientPoly m

theorem modulus_monic {n : ℕ} (m : Fin (n+1)→R) : (modulus m).Monic :=
  monic_X_pow_sub (degree_sum_fin_lt m)

theorem modulus_degree [Nontrivial R] {n : ℕ} (m : Fin (n+1)→R) :
    (modulus m).degree=(n+1:ℕ) := by
  unfold modulus
  have lt : (coefficientPoly m).degree<((X:R[X])^(n+1)).degree:=by
    rw [degree_X_pow]
    exact degree_sum_fin_lt m
  rw [degree_sub_eq_left_of_degree_lt lt,degree_X_pow]

theorem modulus_map {n : ℕ} (f : R→+*S) (m : Fin (n+1)→R) :
    (modulus m).map f=modulus (fun i=>f (m i)) := by
  simp [modulus,coefficientPoly,Polynomial.map_sum]

/-- Raw finite coordinates; all arithmetic below is on arrays of
exactly the fixed degree. The coefficient vector m specifies
X^(n+1)=sum m_i X^i. -/
structure Model {n : ℕ} (m : Fin (n+1)→R) where
  data : Vector R (n+1)
  deriving DecidableEq

variable {n : ℕ} {m : Fin (n+1)→R}

def ofCoeffs (a : Fin (n+1)→R) : Model m := ⟨Vector.ofFn a⟩
def coeff (a : Model m) (i : Fin (n+1)) : R := a.data.get i

omit [CommRing R] in
@[simp] theorem coeff_ofCoeffs (a : Fin (n+1)→R) (i : Fin (n+1)) :
    coeff (ofCoeffs (m:=m) a) i=a i := by
  exact Vector.getElem_ofFn i.isLt

omit [CommRing R] in
private theorem coeffs_ofCoeffs (a : Fin (n+1)→R) :
    coeff (ofCoeffs (m:=m) a) = a := funext (coeff_ofCoeffs (m:=m) a)

omit [CommRing R] in
theorem Model.eq_fields {a b : Model m} (h : ∀i,coeff a i=coeff b i) : a=b := by
  cases a with
  | mk aa =>
    cases b with
    | mk bb =>
      congr 1
      apply Vector.ext
      intro i hi
      exact h ⟨i,hi⟩

def constant (a : R) : Model m := ofCoeffs (fun i=>if i=0 then a else 0)
def plus (a b : Model m) : Model m := ofCoeffs (fun i=>coeff a i+coeff b i)
def scale (r : R) (a : Model m) : Model m := ofCoeffs (fun i=>r*coeff a i)
def neg (a : Model m) : Model m := scale (-1) a
def minus (a b : Model m) : Model m := plus a (neg b)

def timesX (a : Model m) : Model m :=
  ofCoeffs (fun i=>coeff a (Fin.last n)*m i+
    Fin.cases 0 (fun j=>coeff a j.castSucc) i)

def hornerTimes (b : Model m) : List R→Model m
  | []=>constant 0
  | a::as=>plus (scale a b) (timesX (hornerTimes b as))

def times (a b : Model m) : Model m := hornerTimes b (List.ofFn (coeff a))

def power (a : Model m) : ℕ→Model m
  | 0=>constant 1
  | k+1=>times (power a k) a

section Read
private noncomputable def finiteRead {d : ℕ} (f : R→+*S) (x : S) (a : Fin d→R) : S :=
  ∑ i,f (a i)*x^i.val

private theorem finiteRead_const (f : R→+*S) (x : S) (a : R) :
    finiteRead f x (fun i : Fin (n+1)=>if i=0 then a else 0)=f a := by
  unfold finiteRead
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ ne
    simp [ne]
  · simp

private theorem finiteRead_add {d : ℕ} (f : R→+*S) (x : S) (a b : Fin d→R) :
    finiteRead f x (fun i=>a i+b i)=finiteRead f x a+finiteRead f x b := by
  simp only [finiteRead,map_add,add_mul,Finset.sum_add_distrib]

private theorem finiteRead_scale {d : ℕ} (f : R→+*S) (x : S) (a : Fin d→R) (r : R) :
    finiteRead f x (fun i=>r*a i)=f r*finiteRead f x a := by
  unfold finiteRead
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,mul_assoc]

private theorem finiteRead_shift (f : R→+*S) (x : S) (m a : Fin (n+1)→R)
    (root : x^(n+1)=finiteRead f x m) :
    finiteRead f x (fun i=>a (Fin.last n)*m i+
      Fin.cases 0 (fun j=>a j.castSucc) i)=x*finiteRead f x a := by
  have shift : finiteRead f x (Fin.cases 0 (fun j : Fin n=>a j.castSucc))=
      x*(∑ j : Fin n,f (a j.castSucc)*x^j.val) := by
    unfold finiteRead
    rw [Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.cases_zero,map_zero,zero_mul,zero_add,Fin.cases_succ,Fin.val_succ,pow_succ]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have split : finiteRead f x a=(∑ j : Fin n,f (a j.castSucc)*x^j.val)+
      f (a (Fin.last n))*x^n := by
    unfold finiteRead
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
  rw [finiteRead_add,finiteRead_scale,←root,shift,split,pow_succ]
  ring

private def listRead (f : R→+*S) (x : S) : List R→S
  | []=>0
  | a::as=>f a+x*listRead f x as

private theorem listRead_ofFn {d : ℕ} (f : R→+*S) (x : S) (a : Fin d→R) :
    listRead f x (List.ofFn a)=finiteRead f x a := by
  induction d with
  | zero=>simp [List.ofFn_zero,listRead,finiteRead]
  | succ d ih=>
    rw [List.ofFn_succ,listRead,ih]
    unfold finiteRead
    rw [Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

end Read

@[no_expose] noncomputable def denote (a : Model m) : AdjoinRoot (modulus m) :=
  finiteRead (AdjoinRoot.of (modulus m)) (AdjoinRoot.root (modulus m)) (coeff a)

private theorem mk_coefficientPoly (m : Fin (n+1)→R) (a : Fin (n+1)→R) :
    AdjoinRoot.mk (modulus m) (coefficientPoly a)=
      finiteRead (AdjoinRoot.of (modulus m)) (AdjoinRoot.root (modulus m)) a := by
  simp only [coefficientPoly,finiteRead,map_sum,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]

theorem denote_mk (a : Model m) :
    denote a=AdjoinRoot.mk (modulus m) (coefficientPoly (coeff a)) :=
  (mk_coefficientPoly m (coeff a)).symm

private theorem coefficientPoly_coeff {d : ℕ} (a : Fin d→R) (i : Fin d) :
    (coefficientPoly a).coeff i.val=a i := by
  unfold coefficientPoly
  simp_rw [C_mul_X_pow_eq_monomial,finsetSum_coeff,coeff_monomial_apply,Fin.val_eq_val]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem denote_injective [Nontrivial R] : Function.Injective (denote (m:=m)) := by
  intro a b eq
  rw [denote_mk,denote_mk] at eq
  have e:=congrArg (AdjoinRoot.modByMonicHom (modulus_monic m)) eq
  have small (a : Model m) : (coefficientPoly (coeff a))%ₘ(modulus m)=coefficientPoly (coeff a) := by
    apply (modByMonic_eq_self_iff (modulus_monic m)).mpr
    rw [modulus_degree]
    exact degree_sum_fin_lt (coeff a)
  simp only [AdjoinRoot.modByMonicHom_mk,small] at e
  apply Model.eq_fields
  intro i
  have h:=congrArg (fun p : R[X]=>p.coeff i.val) e
  simpa only [coefficientPoly_coeff] using h

theorem denote_const (a : R) :
    denote (constant (m:=m) a)=AdjoinRoot.of (modulus m) a := by
  simp only [denote,constant,coeffs_ofCoeffs]
  exact finiteRead_const (n:=n) (AdjoinRoot.of (modulus m)) (AdjoinRoot.root (modulus m)) a

theorem denote_add (a b : Model m) : denote (plus a b)=denote a+denote b := by
  simp only [denote,plus,coeffs_ofCoeffs,finiteRead_add]

theorem denote_scale (r : R) (a : Model m) :
    denote (scale r a)=AdjoinRoot.of (modulus m) r*denote a := by
  simp only [denote,scale,coeffs_ofCoeffs,finiteRead_scale]

theorem denote_neg (a : Model m) : denote (neg a)=-denote a := by
  rw [neg,denote_scale,map_neg,map_one,neg_one_mul]

theorem denote_sub (a b : Model m) : denote (minus a b)=denote a-denote b := by
  rw [minus,denote_add,denote_neg,sub_eq_add_neg]

private theorem root_power :
    AdjoinRoot.root (modulus m)^(n+1)=
      finiteRead (AdjoinRoot.of (modulus m)) (AdjoinRoot.root (modulus m)) m := by
  have h : AdjoinRoot.mk (modulus m) (modulus m)=0:=AdjoinRoot.mk_self
  change AdjoinRoot.mk (modulus m) ((X:R[X])^(n+1)-coefficientPoly m)=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,mk_coefficientPoly] at h
  exact sub_eq_zero.mp h

theorem denote_shift (a : Model m) :
    denote (timesX a)=AdjoinRoot.root (modulus m)*denote a := by
  simp only [denote,timesX,coeffs_ofCoeffs]
  exact finiteRead_shift _ _ m (coeff a) (root_power (m:=m))

private theorem denote_horner (b : Model m) (a : List R) :
    denote (hornerTimes b a)=
      listRead (AdjoinRoot.of (modulus m)) (AdjoinRoot.root (modulus m)) a*denote b := by
  induction a with
  | nil=>simp [hornerTimes,listRead,denote_const]
  | cons a as ih=>
    rw [hornerTimes,denote_add,denote_scale,denote_shift,ih,listRead]
    ring

theorem denote_mul (a b : Model m) : denote (times a b)=denote a*denote b := by
  rw [times,denote_horner,listRead_ofFn]
  rfl

instance : Zero (Model m) := ⟨constant 0⟩
instance : One (Model m) := ⟨constant 1⟩
instance : Add (Model m) := ⟨plus⟩
instance : Neg (Model m) := ⟨neg⟩
instance : Sub (Model m) := ⟨minus⟩
instance : Mul (Model m) := ⟨times⟩
instance : NatCast (Model m) := ⟨fun k=>constant (k:R)⟩
instance : IntCast (Model m) := ⟨fun k=>constant (k:R)⟩
instance : SMul ℕ (Model m) := ⟨fun k a=>scale (k:R) a⟩
instance : SMul ℤ (Model m) := ⟨fun k a=>scale (k:R) a⟩
instance : Pow (Model m) ℕ := ⟨power⟩

theorem denote_zero : denote (0:Model m)=0 := by
  change denote (constant 0)=0
  rw [denote_const,map_zero]

theorem denote_one : denote (1:Model m)=1 := by
  change denote (constant 1)=1
  rw [denote_const,map_one]

theorem denote_nat (k : ℕ) : denote (k:Model m)=k := by
  change denote (constant (k:R))=_
  rw [denote_const,map_natCast]

theorem denote_int (k : ℤ) : denote (k:Model m)=k := by
  change denote (constant (k:R))=_
  rw [denote_const,map_intCast]

theorem denote_nsmul (k : ℕ) (a : Model m) : denote (k • a)=k • denote a := by
  change denote (scale (k:R) a)=_
  rw [denote_scale,map_natCast,nsmul_eq_mul]

theorem denote_zsmul (k : ℤ) (a : Model m) : denote (k • a)=k • denote a := by
  change denote (scale (k:R) a)=_
  rw [denote_scale,map_intCast,zsmul_eq_mul]

theorem denote_pow (a : Model m) (k : ℕ) : denote (a^k)=denote a^k := by
  change denote (power a k)=_
  induction k with
  | zero=>simp [power,denote_const]
  | succ k ih=>rw [power,denote_mul,ih,pow_succ]

/-- The ring operations are the above array algorithms. The
noncomputable interpretation is used only in the proof of laws,
not to choose any coordinate. -/
noncomputable instance [Nontrivial R] : CommRing (Model m) :=
  Function.Injective.commRing (denote (m:=m)) denote_injective
    denote_zero denote_one denote_add denote_mul denote_neg denote_sub
    denote_nsmul denote_zsmul denote_pow denote_nat denote_int

instance [Nontrivial R] : Nontrivial (Model m) := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  have e:=congrArg (fun a : Model m=>coeff a 0) h
  change coeff (constant (m:=m) 0) 0=coeff (constant (m:=m) 1) 0 at e
  exact (zero_ne_one : (0:R) ≠ 1) (by simpa [constant] using e)

noncomputable def toAdjoinRoot [Nontrivial R] : Model m→+*AdjoinRoot (modulus m) where
  toFun:=denote
  map_zero':=denote_zero
  map_one':=denote_one
  map_add':=denote_add
  map_mul':=denote_mul

theorem toAdjoinRoot_injective [Nontrivial R] : Function.Injective (toAdjoinRoot (m:=m)) :=
  denote_injective

def generator : Model m := timesX (constant 1)

theorem toAdjoinRoot_constant [Nontrivial R] (r : R) :
    toAdjoinRoot (m:=m) (constant r)=AdjoinRoot.of (modulus m) r := denote_const r

theorem toAdjoinRoot_generator [Nontrivial R] :
    toAdjoinRoot (m:=m) generator=AdjoinRoot.root (modulus m) := by
  change denote (timesX (constant (m:=m) (1:R)))=_
  rw [denote_shift,denote_const,map_one,mul_one]

/-- An actual root of the monic model polynomial gives a ring map
of the computational coefficient model to any target ring. -/
noncomputable def lift [Nontrivial R] (f : R→+*S) (x : S)
    (root : (modulus m).eval₂ f x=0) : Model m→+*S :=
  (AdjoinRoot.lift f x root).comp (toAdjoinRoot (m:=m))

theorem lift_constant [Nontrivial R] (f : R→+*S) (x : S)
    (root : (modulus m).eval₂ f x=0) (r : R) :
    lift f x root (constant r)=f r := by
  unfold lift
  rw [RingHom.comp_apply,toAdjoinRoot_constant]
  exact AdjoinRoot.lift_of root

theorem lift_generator [Nontrivial R] (f : R→+*S) (x : S)
    (root : (modulus m).eval₂ f x=0) : lift f x root (generator (m:=m))=x := by
  unfold lift
  rw [RingHom.comp_apply,toAdjoinRoot_generator]
  exact AdjoinRoot.lift_root root

theorem checked_unit [Nontrivial R] (a inv : Model m) (h : a*inv=1) : IsUnit a :=
  isUnit_iff_exists_inv.mpr ⟨inv,h⟩

end RKResearch.Certified.MonicCoefficientModel
