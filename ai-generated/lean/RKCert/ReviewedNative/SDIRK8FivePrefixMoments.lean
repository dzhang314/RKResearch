module

public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.SDIRK8CubicShiftedCoordinates
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.FivePrefix
open GradedPathHeight.Words ShiftedWords CubicReads IntegerPolyRootReplay
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
variable {A : Matrix I I K} {b : I→K}

/-- Integral coefficients of the five ordinary moments of the real output
row, indexed from the constant through the fourth power of the clock. -/
def momentCoeffs : ℕ → List ℤ
  | 0 => [1680,-20160,60480,-40320]
  | 1 => [336,-5040,20160,-20160]
  | 2 => [112,-2016,10080,-13440]
  | 3 => [48,-1008,6048,-10080]
  | 4 => [24,-576,4032,-8064]
  | _ => []

def M {R : Type*} [CommRing R] (g : R) (k : ℕ) := eval (momentCoeffs k) g

theorem model_coeffs (g : K) {k : ℕ} (hk : k≤4) :
    (40320:K)*model (List.replicate 3 (.hop g)) (k+1)=M g k := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [M,momentCoeffs,eval,model,List.replicate_succ] <;> ring

theorem true_moments (o : HasOrder 8 A b) (g : K) {k : ℕ} (hk : k≤4) :
    (40320:K)*(bw (edgeMatrix A g) 3 b ⬝ᵥ (fun i=>nodes A i^k))=M g k := by
  have tr:=reading_normTree o (List.replicate 3 (.hop g)) (clockTree k)
    (by rw [order_clockTree,List.length_replicate];omega)
  rw [order_clockTree,normTree_clockTree,read_hops_only] at tr
  rw [fw,Matrix.dotProduct_mulVec] at tr
  exact (congrArg (fun u:K=>40320*u) tr).trans (model_coeffs g hk)

theorem hop_zero (A : Matrix I I K) (g : K) {v : I→K} {k : ℕ} (hv : v∈zeroSpace A k) :
    (edgeMatrix A g *ᵥ v)∈zeroSpace A (k+1) := by
  change mat (edgeMatrix A g) v∈zeroSpace A (k+1)
  rw [edge_apply]
  exact (zeroSpace A _).sub_mem (mat_zeroSpace_charZero A k hv)
    ((zeroSpace A _).smul_mem g (zeroSpace_mono A (by omega : k≤k+1) hv))

theorem three_hops_zero (o : HasOrder 8 A b) (g : K) {v : I→K} (hv : v∈zeroSpace A 4) :
    bw (edgeMatrix A g) 3 b ⬝ᵥ v=0 := by
  have z:=hop_zero A g (hop_zero A g (hop_zero A g hv))
  have res:=probe_zeroSpace o (j:=7) (k:=0) (by decide) z
  change (∑ j,(b j*nodes A j^0)*_) = 0 at res
  simp only [pow_zero,mul_one] at res
  have eq : fw (edgeMatrix A g) 1 (fw (edgeMatrix A g) 1 (fw (edgeMatrix A g) 1 v)) =
      fw (edgeMatrix A g) 3 v := by rw [fw_fw,fw_fw]
  have hh : b ⬝ᵥ fw (edgeMatrix A g) 1 (fw (edgeMatrix A g) 1 (fw (edgeMatrix A g) 1 v))=0:=by
    simpa only [fw,pow_one,dotProduct] using res
  rw [eq,fw,Matrix.dotProduct_mulVec] at hh
  exact hh

theorem defect_pays (o : HasOrder 8 A b) (g : K) {k : ℕ} (hk : k≤2) :
    bw (edgeMatrix A g) 3 b ⬝ᵥ (fun i=>monomialStageDefect A 1 i*nodes A i^k)=0 := by
  apply three_hops_zero o
  have d:=monomialStageDefect_mem A 1
  have d1:=diag_zeroSpace A 2 d
  have d2:=diag_zeroSpace A 3 d1
  have span : k=0 ∨ k=1 ∨ k=2:=by omega
  rcases span with rfl|rfl|rfl
  · simpa only [pow_zero,mul_one] using zeroSpace_mono A (by decide : 2≤4) d
  · have m:=zeroSpace_mono A (by decide : 3≤4) d1
    change (fun i=>nodes A i*monomialStageDefect A 1 i)∈zeroSpace A 4 at m
    simpa only [pow_one,mul_comm] using m
  · change (fun i=>nodes A i*(nodes A i*monomialStageDefect A 1 i))∈zeroSpace A 4 at d2
    simpa only [pow_two,mul_left_comm,mul_assoc,mul_comm] using d2

theorem squared_pays (o : HasOrder 8 A b) (g : K) :
    bw (edgeMatrix A g) 3 b ⬝ᵥ (fun i=>(monomialStageDefect A 1 i)^2)=0 := by
  apply three_hops_zero o
  have h:=zeroSpace_mul (monomialStageDefect_mem A 1) (monomialStageDefect_mem A 1)
  simpa only [pow_two,Pi.mul_def] using h

end RKResearch.Certified.Graded.FivePrefix
