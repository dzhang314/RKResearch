module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor
import RKCert.ReviewedNative.IntegerChunkedBezout
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read only the head of each canonical diagonal list in a nilpotent
coefficient chart. Keep the original two Horner variables and the
outer-band positions, with no numerical fixture or source duplication. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open IntegerPolyRootReplay

variable {R : Type*} [CommRing R]

def truncateTensorDiagonals (n : ℕ) (T : List (List ZP)) : List (List ZP) :=
  T.map (fun row=>row.map (fun z=>z.take n))

theorem eval_integer_take_of_power_zero (g : R) (n : ℕ) (zero : g^n=0) (z : ZP) :
    eval z g=eval (z.take n) g := by
  by_cases h : n≤z.length
  · have e:=IntegerPolyRootReplay.Chunked.eval_append (z.take n) (z.drop n) g
    simpa only [List.take_append_drop,List.length_take,Nat.min_eq_left h,zero,zero_mul,add_zero] using e
  · rw [List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem tensor_value_nilpotent_diagonal_cut (g a b : R) (n : ℕ) (zero : g^n=0)
    (T : List (List ZP)) :
    tensorValue g a b T=tensorValue g a b (truncateTensorDiagonals n T) := by
  unfold tensorValue
  apply congrArg (horner b)
  simp only [truncateTensorDiagonals,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro row _
  apply congrArg (horner a)
  apply List.map_congr_left
  intro atom _
  exact eval_integer_take_of_power_zero g n zero atom

private theorem horner_append_tensor (z : R) (p q : List R) :
    horner z (p++q)=horner z p+z^p.length*horner z q := by
  induction p with
  | nil => simp only [List.nil_append,List.length_nil,horner,pow_zero,one_mul,zero_add]
  | cons h p ih =>
    simp only [List.cons_append,List.length_cons,horner,ih,pow_succ]
    ring

theorem tensor_value_append (g a b : R) (T U : List (List ZP)) :
    tensorValue g a b (T++U)=tensorValue g a b T+b^T.length*tensorValue g a b U := by
  simp only [tensorValue,List.map_append,horner_append_tensor,List.length_map]

def weightedTensorBands (g a b : R) : ℕ→List (List (List ZP))→R
  | _,[]=>0
  | k,T::Ts=>b^k*tensorValue g a b T+weightedTensorBands g a b (k+T.length) Ts

/-- Any fixed partition gives an exact sum of small stock band
reads. The power of b is the original list offset. -/
theorem tensor_value_from_weighted_bands (g a b : R) (k : ℕ) (Ts : List (List (List ZP))) :
    b^k*tensorValue g a b Ts.flatten=weightedTensorBands g a b k Ts := by
  induction Ts generalizing k with
  | nil => simp only [List.flatten_nil,weightedTensorBands,tensorValue,List.map_nil,horner,mul_zero]
  | cons T Ts ih =>
    simp only [List.flatten_cons,tensor_value_append,weightedTensorBands,←ih]
    rw [mul_add,←mul_assoc,←pow_add]

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
