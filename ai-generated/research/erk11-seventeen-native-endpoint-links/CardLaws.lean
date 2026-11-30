module

public import CardCode
public import RefSound
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
namespace ERKPhysical.Cards
open Polynomial Finset
noncomputable def pol : List ℝ→ℝ[X]
  | []=>0
  | a::as=>C a+X*pol as
theorem ev_is_eval (x : ℝ) (cs : List ℝ) : ev arReal x cs= (pol cs).eval x := by
  induction cs with
  | nil=>simp [ev,pol,arReal]
  | cons a cs ih=>simpa [ev,pol,arReal] using congrArg (fun y:ℝ=>a+x*y) ih
private theorem second_pol (x z : ℝ) (cs : List ℝ) :
    pol (second arReal x z cs)=C z+(X-C x)*pol cs := by
  induction cs generalizing z with
  | nil=>simp [second,pol]
  | cons a cs ih=>
    rw [second,pol,ih,pol]
    simp only [arReal,map_add,map_neg,map_mul]
    ring
theorem addRoot_pol (x : ℝ) (cs : List ℝ) : pol (addRoot arReal x cs)=(X-C x)*pol cs := by
  cases cs with
  | nil=>simp [addRoot,pol]
  | cons a cs=>rw [addRoot,pol,second_pol,pol];simp only [arReal,map_mul,map_neg];ring
private theorem fold_pol (xs cs : List ℝ) :
    pol (xs.foldl (fun p x=>addRoot arReal x p) cs)=(xs.map (fun x=>X-C x)).prod*pol cs := by
  induction xs generalizing cs with
  | nil=>simp
  | cons x xs ih=>simp only [List.foldl_cons,ih,addRoot_pol,List.map_cons,List.prod_cons];ring
theorem poly_as_prod (xs : List ℝ) :
    pol (poly arReal xs)=(xs.map (fun x=>X-C x)).prod := by
  rw [poly,fold_pol];simp [pol,arReal]
private theorem second_length {α} (o : Arithmetic α) (a b : α) (cs : List α) :
    (second o a b cs).length=cs.length+1 := by
  induction cs generalizing b with
  | nil=>rfl
  | cons x xs ih=>simp [second,ih]
private theorem addRoot_length {α} (o : Arithmetic α) (a : α) (cs : List α) (h:cs≠[]) :
    (addRoot o a cs).length=cs.length+1 := by
  cases cs with
  | nil=>contradiction
  | cons x xs=>simp [addRoot,second_length]
private theorem fold_length {α} (o : Arithmetic α) (xs cs : List α) (h:cs≠[]) :
    (xs.foldl (fun p x=>addRoot o x p) cs).length=cs.length+xs.length := by
  induction xs generalizing cs with
  | nil=>simp
  | cons x xs ih=>
    have h1:=addRoot_length o x cs h
    have hn : addRoot o x cs≠[] := by intro e;rw [e] at h1;simp at h1
    simp only [List.foldl_cons,ih _ hn,h1,List.length_cons];omega
theorem poly_length {α} (o : Arithmetic α) (xs : List α) :
    (poly o xs).length=xs.length+1 := by
  rw [poly,fold_length _ _ _ (by simp)];simp;omega
theorem bm_sum (cs : List ℝ) (s : ℝ) (j : Nat) : bm arReal s j cs=s+
    ∑ i∈range cs.length, (pol cs).coeff i*simpleMoment arReal (j+i) := by
  induction cs generalizing s j with
  | nil=>simp [bm]
  | cons a cs ih=>
    rw [bm,ih,List.length_cons,Finset.sum_range_succ']
    simp only [pol,coeff_add,coeff_X_mul_zero,coeff_X_mul,coeff_C_zero,coeff_C_succ,zero_add,
      add_zero,Nat.add_zero,arReal]
    simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    ring
noncomputable def mu (n : Nat) : ℝ[X] →ₗ[ℝ] ℝ :=
    ∑ k∈range n,(simpleMoment arReal k) • Polynomial.lcoeff ℝ k
theorem mu_apply (n : Nat) (P : ℝ[X]) :
    mu n P=∑ i∈range n,P.coeff i*simpleMoment arReal i := by
  simp [mu,LinearMap.sum_apply,LinearMap.smul_apply,mul_comm]
theorem bm_mu (cs : List ℝ) : bm arReal (arReal.lit 0 1) 0 cs=mu cs.length (pol cs) := by
  rw [bm_sum,mu_apply];simp [arReal]
end ERKPhysical.Cards
