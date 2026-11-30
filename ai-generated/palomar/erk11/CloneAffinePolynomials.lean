module

public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

namespace ERK11CloneLagrange
open Polynomial Finset

variable {K I : Type*} [Field K] [DecidableEq I]

noncomputable def den (s : Finset I) (z : I→K) (i : I) : K :=
  ∏ j∈s.erase i,(z i-z j)

noncomputable def rootProd (s : Finset I) (z : I→K) (i : I) : K[X] :=
  ∏ j∈s.erase i,(X-C (z j) : K[X])

noncomputable def lag (s : Finset I) (z : I→K) (x : K) (i : I) : K :=
  (den s z i)⁻¹*(rootProd s z i).eval x

theorem inv_den (s : Finset I) (z : I→K) (i : I) :
    (den s z i)⁻¹=Lagrange.nodalWeight s z i := by
  rw [den,Lagrange.nodalWeight,Finset.prod_inv_distrib]

theorem lag_eq (s : Finset I) (z : I→K) (x : K) (i : I) (hi : i∈s) :
    lag s z x i=(Lagrange.basis s z i).eval x := by
  rw [lag,inv_den,Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ←Lagrange.nodal_erase_eq_nodal_div hi,Lagrange.nodal_eq,eval_mul,eval_C]
  rfl

theorem constant (s : Finset I) (z : I→K) (x : K)
    (hz : Set.InjOn z s) (hs : s.Nonempty) :
    ∑ i∈s,lag s z x i=1 := by
  calc
    (∑ i∈s,lag s z x i)=(∑ i∈s,Lagrange.basis s z i).eval x := by
      rw [eval_finsetSum]
      exact Finset.sum_congr rfl (fun i hi=>lag_eq s z x i hi)
    _=1 := by rw [Lagrange.sum_basis hz hs,eval_one]

theorem reproduces (s : Finset I) (z : I→K) (x : K) (hz : Set.InjOn z s)
    (p : K[X]) (hp : p.degree<(s.card:WithBot Nat)) :
    (∑ i∈s,lag s z x i*p.eval (z i))=p.eval x := by
  calc
    (∑ i∈s,lag s z x i*p.eval (z i))=((Lagrange.interpolate s z) (fun i=>p.eval (z i))).eval x := by
      rw [Lagrange.interpolate_apply,eval_finsetSum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [eval_mul,eval_C,lag_eq s z x i hi,mul_comm]
    _=p.eval x := congrArg (eval x) (Lagrange.eq_interpolate hz hp).symm

theorem linear (s : Finset I) (z : I→K) (x : K) (hz : Set.InjOn z s) (hs : 1<s.card) :
    ∑ i∈s,lag s z x i*z i=x := by
  have hx : (X:K[X]).degree < (s.card:WithBot Nat) := by
    rw [degree_X]
    exact WithBot.coe_lt_coe.mpr hs
  simpa only [eval_X] using reproduces s z x hz X hx

/-- Reproduction of any polynomial below the top competing degree
cancels its highest interpolation coefficient. -/
theorem barycentric_of_degree (s : Finset I) (z : I→K) (hz : Set.InjOn z s)
    (p : K[X]) (hs : 1<s.card) (hp : p.degree < ((s.card-1:Nat):WithBot Nat)) :
    ∑ i∈s,(den s z i)⁻¹*p.eval (z i)=0 := by
  have hlt : s.card-1<s.card := by omega
  have hi : p=Lagrange.interpolate s z (fun i=>p.eval (z i)) :=
    Lagrange.eq_interpolate hz (hp.trans (WithBot.coe_lt_coe.mpr hlt))
  have eq := congrArg (fun p : K[X]=>p.coeff (s.card-1)) hi
  change p.coeff (s.card-1)=(Lagrange.interpolate s z
    (fun i=>p.eval (z i))).coeff (s.card-1) at eq
  have h0 : p.coeff (s.card-1)=0 := coeff_eq_zero_of_degree_lt hp
  rw [h0,Lagrange.interpolate_apply,finsetSum_coeff] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_C_mul,den,←Lagrange.leadingCoeff_basis hz hi,leadingCoeff,Lagrange.natDegree_basis hz hi,mul_comm]

/-- The unscaled barycentric covector annihilates constants whenever there
are at least two distinct nodes, independent of where the fresh node lies. -/
theorem barycentric_zero (s : Finset I) (z : I→K) (hz : Set.InjOn z s) (hs : 1<s.card) :
    ∑ i∈s,(den s z i)⁻¹=0 := by
  have hd : (1 : K[X]).degree < ((s.card-1:Nat):WithBot Nat) := by
    rw [degree_one]
    change ((0:Nat):WithBot Nat)<_
    exact WithBot.coe_lt_coe.mpr (Nat.sub_pos_of_lt hs)
  simpa using barycentric_of_degree s z hz 1 hs hd

#print axioms constant
#print axioms reproduces
#print axioms barycentric_zero
end ERK11CloneLagrange
