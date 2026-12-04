module

public import RKCert.ReviewedNative.SDIRK8FrontSectionNormCircuit
public import RKCert.ReviewedNative.GradedSylvesterEvaluationRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing

/-- The integer matrix 720 times the inverse of evaluation at 0,…,6.
Each moment identity is checked separately over the integers. -/
def inverseRows : Fin 7→Fin 7→ℤ :=
  ![![720,0,0,0,0,0,0],
    ![-1764,4320,-5400,4800,-2700,864,-120],
    ![1624,-6264,10530,-10160,5940,-1944,274],
    ![-735,3480,-6915,7440,-4605,1560,-225],
    ![175,-930,2055,-2420,1605,-570,85],
    ![-21,120,-285,360,-255,96,-15],
    ![1,-6,15,-20,15,-6,1]]

theorem inverse_power (i k : Fin 7) :
    (∑j:Fin 7,inverseRows i j*(j.val:ℤ)^k.val)=(if k=i then 720 else 0) := by
  fin_cases i <;> fin_cases k <;> decide

theorem inverse_power_cast {R : Type*} [CommRing R] (i k : Fin 7) :
    (∑j:Fin 7,(inverseRows i j:R)*(j.val:R)^k.val)=(if k=i then 720 else 0) := by
  have h := congrArg (fun x : ℤ=>(x:R)) (inverse_power i k)
  by_cases e : k=i
  · simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,e,ite_true] using h
  · simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_zero,e,ite_false] using h

theorem recover_scaled {K : Type*} [Field K] (p : K[X]) (deg : p.natDegree≤6) (i : Fin 7) :
    (∑j:Fin 7,(inverseRows i j:K)*p.eval (j.val:K))=720*p.coeff i := by
  have at_sample (j : Fin 7) : p.eval (j.val:K)=∑k:Fin 7,p.coeff k*(j.val:K)^k.val := by
    rw [←PaddedProjection.read_coefficients p 7 (j.val:K) (by omega)]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  calc
    _=∑j:Fin 7,∑k:Fin 7,(inverseRows i j:K)*(p.coeff k*(j.val:K)^k.val) := by
      simp only [at_sample,Finset.mul_sum]
    _=∑k:Fin 7,∑j:Fin 7,(inverseRows i j:K)*(p.coeff k*(j.val:K)^k.val) := Finset.sum_comm
    _=∑k:Fin 7,p.coeff k*(∑j:Fin 7,(inverseRows i j:K)*(j.val:K)^k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 720*p.coeff i := by
      simp only [inverse_power_cast,mul_ite,mul_zero]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro k _ hk
        simp [hk]
      · intro hn
        exact (hn (Finset.mem_univ i)).elim

/-- In characteristic 337, 22 is the inverse of 720. This extracts actual
sextic coefficients from seven small opening residues, with no large
polynomial expansion or assumption on the highest coefficient. -/
def recoveredCoefficient (v : Fin 7→Expr) (i : Fin 7) : Expr :=
  .coeff 22 (Section3.sumE (fun j=>.coeff (inverseRows i j) (v j)))

theorem recover_value {K : Type*} [Field K] (char : (337:K)=0) (x : K)
    (p : K[X]) (deg : p.natDegree≤6) (v : Fin 7→Expr)
    (actual : ∀j,Packing.read x (v j)=p.eval (j.val:K)) (i : Fin 7) :
    Packing.read x (recoveredCoefficient v i)=p.coeff i := by
  have adj : (22:K)*720=1 := by
    calc
      _=(47:K)*337+1 := by norm_num
      _=1 := by rw [char,mul_zero,zero_add]
  rw [recoveredCoefficient,show Packing.read x (.coeff 22
    (Section3.sumE (fun j=>.coeff (inverseRows i j) (v j))))=
      (22:K)*Packing.read x (Section3.sumE (fun j=>.coeff (inverseRows i j) (v j))) by
        simp only [Packing.read,Int.cast_ofNat]]
  simp only [Section3.sum_value,Packing.read,actual]
  rw [recover_scaled p deg i,←mul_assoc,adj,one_mul]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
