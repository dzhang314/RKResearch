module

public import RKCert.ReviewedNative.SDIRK8CubicFirstRowReads

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- The two pure cubic identities use genuine chronological evaluations
from before and at the first clock departure, even if their original
weights are zero or the first clock occurs repeatedly. -/
theorem physical_identities (h : HasOrder 8 A b) (width : s+1≤10)
    (low : A.IsLowerTriangular) (g : K) (ng : g≠0) (hd : ∀ i,A i i=g) :
    (∃ y : Fin (s+1),nodes A y≠g ∧ (∀ (j : Fin (s+1)), (j < y) → nodes A j=g) ∧
      g^2 • (diag (nodes A) (D2 A)-g • D2 A)=
        firstQuadratic g (nodes A y) • (mat A (D2 A)-g • D2 A)) ∧
    (2:K) • mat A ((nodes A)^2)=mat A (mat A (nodes A))+diag (nodes A) (mat A (nodes A)) := by
  obtain ⟨y,out,prev⟩:=departure_exists h g
  have beforeZero (j : Fin (s+1)) (lt : j < 0) : nodes A j=g := (Fin.not_lt_zero j lt).elim
  have atZero : nodes A 0=g := by
    change (A *ᵥ 1) 0=g
    rw [lowerTriangular_mulVec_pivot low 0 1 (fun j z=>(Fin.not_lt_zero j z).elim),hd]
    exact mul_one g
  let F:=zeroSpace A 3
  let v:=mat A (D2 A)-g • D2 A
  have d : D2 A ∈ zeroSpace A 2 := monomialStageDefect_mem A 1
  have dF : D2 A∈F:=zeroSpace_mono A (by decide : 2≤3) d
  have mF : mat A (D2 A)∈F:=mat_zeroSpace h 2 (by decide) d
  have cF : diag (nodes A) (D2 A)∈F:=diag_zeroSpace A 2 d
  have vF : v∈F:=F.sub_mem mF (F.smul_mem _ dF)
  have readD : D2 A 0=g^2:=by
    rw [first_quadratic low g hd 0 beforeZero,atZero]
    unfold firstQuadratic
    ring
  have readV : v 0=0:=by
    change (mat A (D2 A)-g • D2 A) 0=0
    rw [first_shift low g hd 0 beforeZero,atZero,sub_self,zero_mul]
  have vY : v y≠0:=by
    change (mat A (D2 A)-g • D2 A) y≠0
    rw [first_shift low g hd y prev]
    exact mul_ne_zero (sub_ne_zero.mpr out) (pow_ne_zero _ ng)
  have cap:=cubic_rank_two_of_ten h width low (fun i=>by simpa only [hd] using ng)
  have detect {z : Fin (s+1)→K} (mem : z∈F) (a : z 0=0) (e : z y=0) : z=0 :=
    zero_from_two_reads (le_of_eq cap) dF vF mem (readD.trans_ne (pow_ne_zero _ ng)) readV vY a e
  have same : D3 A-mat A (D2 A)-diag (nodes A) (D2 A)=0 := detect
    (F.sub_mem (F.sub_mem (monomialStageDefect_mem A 2) mF) cF)
    (first_difference low g hd 0 beforeZero) (first_difference low g hd y prev)
  constructor
  · refine ⟨y,out,prev,sub_eq_zero.mp (detect
      (F.sub_mem (F.smul_mem _ (F.sub_mem cF (F.smul_mem _ dF))) (F.smul_mem _ vF)) ?_ ?_)⟩
    · change g^2*(nodes A 0*D2 A 0-g*D2 A 0)-firstQuadratic g (nodes A y)*v 0=0
      rw [atZero,readV]
      ring
    · change g^2*(nodes A y*D2 A y-g*D2 A y)-firstQuadratic g (nodes A y)*(mat A (D2 A)-g • D2 A) y=0
      rw [first_quadratic low g hd y prev,first_shift low g hd y prev]
      ring
  · ext i
    have eq:=congrFun same i
    rw [cubic_column,quadratic_column,map_sub,map_smul] at eq
    change 3*mat A ((nodes A)^2) i-(nodes A i)^3-
      (2*mat A (mat A (nodes A)) i-mat A ((nodes A)^2) i)-
      nodes A i*(2*mat A (nodes A) i-(nodes A i)^2)=0 at eq
    change 2*mat A ((nodes A)^2) i=mat A (mat A (nodes A)) i+nodes A i*mat A (nodes A) i
    linear_combination eq/2

end RKResearch.Certified.Graded.CubicReads
