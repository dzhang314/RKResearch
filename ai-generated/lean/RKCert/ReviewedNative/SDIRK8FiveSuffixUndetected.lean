module

public import RKCert.ReviewedNative.SDIRK8ReflectedSuffixGates
public import RKCert.ReviewedNative.SDIRK8FortyTwoSquareValue
public import RKCert.ReviewedNative.SDIRK8DualFiveSquare
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords CubicReads RearRead GradedPathHeight IntegerPolyRootReplay
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K} {D : Profile (edgeMatrix A g) b 7}

/-- An arbitrary original seven-cover with five singleton final levels
forces the weighted quadratic defect to vanish at every individual
stage. No full output support, true reverse-height or stage-ordering
assumption within the earlier doubled levels is imposed. -/
theorem five_terminal_undetected (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (u : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (u j)) :
    ∀ i,b i*D2 A i=0 := by
  let c:=fun j=>1-nodes A (u j)
  have all:=cover_full o width low nz hd D
  have sink:=top_sink D all (sing 0).2.1
  obtain ⟨a,w⟩:=weighted_quadratic_line o width low nz hd sink
  by_cases silent : a=0
  · intro i
    rw [w,silent,zero_mul]
  exfalso
  obtain ⟨rt,twice,p,r,t⟩:=reflected_1234_fit o width low nz hd (sing 4) (sing 3) (sing 2) (sing 1) (sing 0)
  have c0 : c 0=g:=by dsimp only [c];rw [(sink_data o width low g nz hd sink).2];ring
  have c2 : c 2=2*c 1-g:=by
    change 1-nodes A (u 2)=2*(1-nodes A (u 1))-g
    dsimp only [rearShift] at twice
    linear_combination twice
  have coords (i : Fin 5) : (carrierScale:K)*c i=eval (clockNum i) g:=by
    have cases : ∀ j : Fin 5,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4:=by decide
    rcases cases i with rfl|rfl|rfl|rfl|rfl
    · rw [c0,node0_read]
    · exact p
    · rw [node2_read g (c 1) p,c2]
    · exact r
    · exact t
  let q:=a⁻¹ • D2 A
  have pure : q∈zeroSpace A 2:=(zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1)
  have norm (i) : b i*q i=signedSecond A b i:=by
    change b i*(a⁻¹*D2 A i)=_
    rw [mul_left_comm,w,←mul_assoc,inv_mul_cancel₀ silent,one_mul]
  exact original_square_nonzero g c rt coords (represented_suffix_square o width low nz hd u sing pure norm)

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
