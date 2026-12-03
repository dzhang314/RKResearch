module

public import Mathlib.Algebra.Polynomial.Roots
public import RKCert.ReviewedNative.GradedPolynomialMomentWindow

@[expose] public section
namespace RKResearch.Certified.PolynomialFunctionGrid
open Polynomial
variable {K : Type*} [Field K]

def Fits (n : ℕ) (f : K→K) := ∃ p : K[X],p.natDegree≤n ∧ ∀ t,p.eval t=f t

theorem constant (c : K) : Fits 0 (fun _=>c) :=
  ⟨C c,by simp,fun _=>eval_C⟩

theorem argument : Fits 1 (fun t : K=>t) :=
  ⟨X,by simp,fun _=>eval_X⟩

theorem Fits.raise {n m : ℕ} {f : K→K} (h : Fits n f) (le : n≤m) : Fits m f := by
  obtain ⟨p,d,e⟩:=h
  exact ⟨p,d.trans le,e⟩

theorem Fits.add {n m : ℕ} {f g : K→K} (h : Fits n f) (k : Fits m g) :
    Fits (max n m) (fun t=>f t+g t) := by
  obtain ⟨p,d,e⟩:=h;obtain ⟨q,b,a⟩:=k
  exact ⟨p+q,natDegree_add_le_of_le d b,fun t=>by rw [eval_add,e,a]⟩

theorem Fits.sub {n m : ℕ} {f g : K→K} (h : Fits n f) (k : Fits m g) :
    Fits (max n m) (fun t=>f t-g t) := by
  obtain ⟨p,d,e⟩:=h;obtain ⟨q,b,a⟩:=k
  exact ⟨p-q,natDegree_sub_le_of_le d b,fun t=>by rw [eval_sub,e,a]⟩

theorem Fits.mul {n m : ℕ} {f g : K→K} (h : Fits n f) (k : Fits m g) :
    Fits (n+m) (fun t=>f t*g t) := by
  obtain ⟨p,d,e⟩:=h;obtain ⟨q,b,a⟩:=k
  exact ⟨p*q,natDegree_mul_le_of_le d b,fun t=>by rw [eval_mul,e,a]⟩

theorem Fits.square {n : ℕ} {f : K→K} (h : Fits n f) :
    Fits (n+n) (fun t=>(f t)^2) := by simpa only [pow_two] using h.mul h

theorem Fits.comp_affine {n : ℕ} {f : K→K} (h : Fits n f) (a b : K) :
    Fits n (fun t=>f (a+b*t)) := by
  obtain ⟨p,d,e⟩:=h
  have c : (C a+C b*X).natDegree≤1:=by
    exact (natDegree_add_le_of_le (show (C a).natDegree≤0 by simp)
      (natDegree_mul_le_of_le (show (C b).natDegree≤0 by simp) (show (X:K[X]).natDegree≤1 by simp)))
  refine ⟨p.comp (C a+C b*X),?_,?_⟩
  · calc
      _ ≤ p.natDegree*(C a+C b*X).natDegree := natDegree_comp_le
      _ ≤ n*1 := Nat.mul_le_mul d c
      _ = n := Nat.mul_one n
  · intro t
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,e]

theorem grid [CharZero K] {n : ℕ} {f g : K→K} (a : Fits n f) (b : Fits n g)
    (h : ∀ i : Fin (n+1),f (i.val:K)=g (i.val:K)) : ∀ t,f t=g t := by
  obtain ⟨p,dp,ep⟩:=a;obtain ⟨q,dq,eq⟩:=b
  have inj : Function.Injective (fun i : Fin (n+1)=>(i.val:K)) :=
    fun _ _ e=>Fin.ext (Nat.cast_injective e)
  have p0:=eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p-q) inj
    (fun i=>by rw [eval_sub,ep,eq,h i,sub_self]) (by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le ((natDegree_sub_le_of_le dp dq).trans (max_self n).le))
  intro t
  rw [←ep,←eq,sub_eq_zero.mp p0]

end RKResearch.Certified.PolynomialFunctionGrid
