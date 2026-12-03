module

public import RKCert.ReviewedNative.FiveSiteCardinalRead
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.FiveSiteCardinal
open scoped BigOperators
variable {K : Type*} [Field K] {c m n : Fin 5→K}

theorem corner_live (distinct : Function.Injective c) (i : Fin 5) : corner c i (c i)≠0 := by
  have sep : ∀ j : Fin 5,j≠0→c i≠c (i+j):=by
    intro j nz eq
    have h:=distinct eq
    have all : ∀ a b : Fin 5,a=a+b→b=0:=by decide
    exact nz (all i j h)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (sep 1 (by decide)))
    (sub_ne_zero.mpr (sep 2 (by decide)))) (sub_ne_zero.mpr (sep 3 (by decide))))
    (sub_ne_zero.mpr (sep 4 (by decide)))

theorem same_first_five (distinct : Function.Injective c)
    (same : ∀ k,k≤4→moment m c k=moment n c k) : m=n := by
  funext i
  apply mul_right_cancel₀ (corner_live distinct i)
  rw [←read_corner_moments,←read_corner_moments,readCorner,readFour,readCorner,readFour,
    same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide),same 4 (by decide)]

/-- Three moments and the first two individual values completely determine
a five-site signed row. An affine cardinal interpolation proves this without
any sign or nonzero hypothesis on vector entries. -/
theorem same_last_three (distinct : Function.Injective c)
    (same : ∀ k,k≤2→moment m c k=moment n c k) (lead0 : m 0=n 0) (lead1 : m 1=n 1) : m=n := by
  let delta:=m-n
  have low (k : ℕ) (lim : k≤2) : moment delta c k=0:=by
    unfold moment
    simp only [delta,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (same k lim)
  have line:=affine_corner delta c (low 0 (by decide)) (low 1 (by decide)) (low 2 (by decide))
  have a0:=line 0
  have a1:=line 1
  have z0 : delta 0=0:=sub_eq_zero.mpr lead0
  have z1 : delta 1=0:=sub_eq_zero.mpr lead1
  rw [z0,zero_mul] at a0
  rw [z1,zero_mul] at a1
  have nz : c 0-c 1≠0:=sub_ne_zero.mpr (fun h=>(by decide : (0:Fin 5)≠1) (distinct h))
  have z3 : moment delta c 3=0:=by
    apply (mul_eq_zero.mp (show (c 0-c 1)*moment delta c 3=0 by linear_combination a1-a0)).resolve_left nz
  have z4 : moment delta c 4=0:=by simpa only [z3,mul_zero,sub_zero,add_zero] using a0.symm
  funext i
  apply sub_eq_zero.mp
  have all:=line i
  rw [z3,z4,mul_zero,sub_zero,mul_zero,add_zero] at all
  exact (mul_eq_zero.mp all).resolve_right (corner_live distinct i)

end RKResearch.Certified.FiveSiteCardinal
