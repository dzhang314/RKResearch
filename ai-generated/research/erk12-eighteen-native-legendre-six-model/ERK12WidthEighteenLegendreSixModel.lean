module
public import ERK12WidthEighteenTerminalModel
public import ERK12WidthEighteenLegendreSixArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse Polynomial
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def minimumLegendreSix (K : Type*) [Field K] : K[X] := by
  classical
  exact ofFn 7 (fun j=>(minimumLegendreSixCoeff j:K))

theorem minimum_legendre_six_nat_degree_le : (minimumLegendreSix K).natDegree≤6 := by
  classical
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem minimum_legendre_six_nonzero : minimumLegendreSix K≠0 := by
  classical
  intro z
  have at0 := congrArg (fun P : K[X] => P.coeff 0) z
  rw [minimumLegendreSix,ofFn_coeff_eq_val_of_lt _ (by decide : 0<7),coeff_zero] at at0
  simp [minimumLegendreSixCoeff] at at0

theorem minimum_legendre_six_eval (x : K) :
    (minimumLegendreSix K).eval x =
      924*x^6-2772*x^5+3150*x^4-1680*x^3+420*x^2-42*x+1 := by
  classical
  rw [minimumLegendreSix,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [minimumLegendreSixCoeff]
  ring

variable [CharZero K]

/-- All six genuine ordinary moments of the fixed lost-origin model
vanish. The only denominators are explicitly bounded integers. -/
theorem minimum_legendre_six_scalar_moments (k : Fin 6) :
    (∑ j : Fin 7,(minimumLegendreSixCoeff j:K)/((k.val+j.val+1:ℕ):K))=0 := by
  have ints : (∑ j : Fin 7,minimumLegendreSixCoeff j * Int.ofNat (27720 / (k.val+j.val+1)))=0 := by
    simpa only [minimumLegendreSixClearedMoment,List.sum_ofFn] using minimum_legendre_six_cleared_moments k
  have casted := congrArg (Int.castRingHom K) ints
  simp only [map_sum,map_mul,map_zero,Int.coe_castRingHom,Int.ofNat_eq_natCast,Int.cast_natCast] at casted
  have scale (j : Fin 7) :
      (minimumLegendreSixCoeff j:K)/((k.val+j.val+1:ℕ):K)*27720=
        (minimumLegendreSixCoeff j:K)*((27720 / (k.val+j.val+1:ℕ):ℕ):K) := by
    let d : ℕ := k.val+j.val+1
    let n : ℕ := 27720/d
    have dn : (d:K)≠0 := Nat.cast_ne_zero.mpr (by dsimp [d]; omega)
    have dd : (d:K)*(n:K)=27720 := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,d,n] using
        congrArg (Nat.cast : ℕ→K) (unitSixDen_divides k j)
    change (minimumLegendreSixCoeff j:K)/(d:K)*27720=(minimumLegendreSixCoeff j:K)*(n:K)
    rw [←dd,←mul_assoc,div_mul_cancel₀ _ dn]
  apply mul_right_cancel₀ (show (27720:K)≠0 by norm_num)
  rw [Finset.sum_mul,zero_mul]
  exact (Finset.sum_congr rfl (fun j _=>scale j)).trans casted

variable {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

omit [CharZero K] in
private theorem minimum_legendre_six_model_eq_coeff :
    evalNodes A (minimumLegendreSix K)=coeffEval A 6 (fun j=>(minimumLegendreSixCoeff j:K)) := by
  classical
  rw [evalNodes_eq_coeffEval A _ minimum_legendre_six_nat_degree_le]
  congr 1
  ext i
  rw [minimumLegendreSix,ofFn_coeff_eq_val_of_lt _ i.isLt]

/-- A true numerical E6 column supported only on zero-weight physical
rows, whose literal origin read is one, has exactly the shifted
Legendre model, by the original anchor and six paid ordinary tests. -/
theorem actual_raw_origin_legendre_six_model
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {v : Fin (s+1)→K} (raw : v∈ghostSpace b)
    (paid : v∈treeSpace A 6) (origin : v 0=1) :
    v-evalNodes A (minimumLegendreSix K)∈zeroSpace A 6 := by
  rw [minimum_legendre_six_model_eq_coeff]
  let a : Fin 7→K := fun j=>(minimumLegendreSixCoeff j:K)
  have p0 : coeffEval A 6 a 0=1 := by
    rw [coeffEval_origin strict]
    norm_num [a,minimumLegendreSixCoeff]
  have pv (k : ℕ) : probe A b k v=0 := by
    change (∑ i,(b i*(nodes A i)^k)*v i)=0
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_right_comm,mem_ghostSpace.mp raw i,zero_mul]
  apply origin_paid_probes_pure strict ho (q:=6) (by decide) (by decide)
    ((treeSpace A 6).sub_mem paid (coeffEval_mem_treeSpace A 6 a))
  · change v 0-coeffEval A 6 a 0=0
    rw [origin,p0,sub_self]
  · intro k hk
    rw [map_sub,pv,probe_coeffEval ho (by omega)]
    have m := minimum_legendre_six_scalar_moments (K:=K) ⟨k,hk⟩
    rw [show (∑ j : Fin 7,a j/((k+j.val+1:ℕ):K))=0 from m,sub_zero]

#print axioms minimum_legendre_six_scalar_moments
#print axioms minimum_legendre_six_eval
#print axioms actual_raw_origin_legendre_six_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
