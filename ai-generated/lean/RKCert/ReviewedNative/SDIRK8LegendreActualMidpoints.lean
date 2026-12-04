module

public import RKCert.ReviewedNative.SDIRK8LegendreDistinctPairs
public import RKCert.ReviewedNative.CenteredLegendreTraces
public import RKCert.ReviewedNative.ClockPairReflectionGeometry
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre
open RKResearch Polynomial FiniteRootedTree Graded MidpointFour
open scoped Polynomial BigOperators Matrix

variable {K : Type*} [Field K]

/-- A physical clock polynomial written in the coordinate centered at
one half. This changes coordinates, not its coefficient domain. -/
noncomputable def centeredCoefficients {n : ℕ} (a : Fin (n+1) → K) : K[X] :=
  ∑ j, C (a j)*(X+C (1/2))^j.val

theorem centeredCoefficients_degree {n : ℕ} (a : Fin (n+1) → K) :
    (centeredCoefficients a).natDegree≤n := by
  unfold centeredCoefficients
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  have hb : (X+C (1/2) : K[X]).natDegree≤1 :=
    (natDegree_add_le _ _).trans (by simp)
  have hj : j.val≤n := by have h := j.isLt; omega
  exact (Nat.mul_le_mul_left _ hb).trans (by simpa only [Nat.mul_one] using hj)

private theorem centeredCoefficients_eval {n : ℕ} (a : Fin (n+1) → K) (x : K) :
    (centeredCoefficients a).eval x=∑ j : Fin (n+1),a j*(x+1/2)^j.val := by
  unfold centeredCoefficients
  change evalRingHom x (∑ j : Fin (n+1), C (a j)*(X+C (1/2))^j.val)=_
  rw [map_sum]
  change (∑ j : Fin (n+1), (C (a j)*(X+C (1/2))^j.val).eval x)=_
  simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X]

variable {I : Type*} [Fintype I]

theorem centeredCoefficients_read {n : ℕ} (A : Matrix I I K) (a : Fin (n+1) → K) (i : I) :
    (centeredCoefficients a).eval (nodes A i-1/2)=coeffEval A n a i := by
  simp only [centeredCoefficients_eval,sub_add_cancel,coeffEval_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,normTree_clockTree]

variable [CharZero K]

private theorem shiftedQuartic_read (x : K) :
    (centeredQuartic K).eval (x-1/2)=8*gauss x := by
  simp only [centeredQuartic,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,gauss]
  ring

private theorem shiftedCubic_read (x : K) :
    (centeredCubic K).eval (x-1/2)=cubicTrace x := by
  simp only [centeredCubic,eval_sub,eval_mul,eval_pow,eval_C,eval_X,cubicTrace]
  ring

private theorem centeredCubicFit_even (q : Fin 4 → K) (x : K) :
    (centeredCoefficients q).eval x+(centeredCoefficients q).eval (-x)=
      2*((centeredCoefficients q).eval 0+(q 2+(3/2)*q 3)*x^2) := by
  simp only [centeredCoefficients_eval]
  norm_num [Fin.sum_univ_succ]; ring

private theorem centeredAffineFit_even (f : Fin 2 → K) (x : K) :
    (centeredCoefficients f).eval x+(centeredCoefficients f).eval (-x)=
      2*(centeredCoefficients f).eval 0 := by
  simp only [centeredCoefficients_eval]
  norm_num [Fin.sum_univ_succ]; ring

variable [DecidableEq K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- On the actual all-dirty width-ten chart, six reflected stages
force exactly two midpoint stages. The supplied stages are indices of
the original tableau, not extra points on an abstract variety. -/
theorem actual_midpoint_count_of_reflected_six
    (o : HasOrder 8 A b) (width : s=10) (lo : A.IsLowerTriangular)
    {g : K} (ng : g≠0) (hd : ∀ i,A i i=g) (dirty : ∀ i,monomialStageDefect A 1 i≠0)
    (T : Finset (Fin s)) (six : 6≤T.card)
    (reflect : ∀ i∈T, ∃ j, nodes A i+nodes A j=1 ∧
      normalizedDefect A g i=normalizedDefect A g j) :
    (Finset.univ.filter (fun i => nodes A i=1/2)).card=2 := by
  let z := normalizedDefect A g
  have zeq : z=(g^2)⁻¹ • monomialStageDefect A 1 := by
    funext i
    exact div_eq_inv_mul _ _
  have pure : z∈zeroSpace A 2 := by
    rw [zeq]
    exact (zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1)
  have live (i) : z i≠0 := div_ne_zero (dirty i) (pow_ne_zero _ ng)
  have nz (i) : A i i≠0 := by rw [hd]; exact ng
  have pairs := clock_defect_pairs_injective o width.le lo nz pure live
  let P (i : Fin s) : K×K := (nodes A i-1/2,z i)
  have inj : Function.Injective P := by
    intro i j e
    have clocks := congrArg Prod.fst e
    have defects := congrArg Prod.snd e
    change nodes A i-1/2=nodes A j-1/2 at clocks
    have c : nodes A i=nodes A j := by linear_combination clocks
    exact pairs (Prod.ext c defects)
  let S := Finset.univ.image P
  let sample := T.image P
  have ten : 10≤S.card := by
    rw [show S.card=(Finset.univ : Finset (Fin s)).card from Finset.card_image_of_injOn inj.injOn]
    simp [width]
  have count : 6≤sample.card := by
    rw [show sample.card=T.card from Finset.card_image_of_injOn inj.injOn]
    exact six
  have included : sample⊆S := by
    intro p ph
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show p∈T.image P from ph)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have reflection : ∀ v∈sample, (-v.1,v.2)∈S := by
    intro v hv
    obtain ⟨i,iT,rfl⟩ := Finset.mem_image.mp (show v∈T.image P from hv)
    obtain ⟨j,c,d⟩ := reflect i iT
    refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Prod.ext ?_ d.symm⟩
    change nodes A j-1/2=-(nodes A i-1/2)
    linear_combination c
  have nzSample : ∀ v∈sample,v.2≠0 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show v∈T.image P from hv)
    exact live i

  obtain ⟨a₀,a₁,a₂,B,four⟩ := normalized_factor o width.le lo ng hd dirty
  obtain ⟨q,f,three⟩ := cubic_trace_factor o width.le lo nz pure live
  let alpha : Fin 3 → K := ![a₀,a₁,a₂]
  let a := C 8*centeredCoefficients alpha
  let D := centeredCoefficients q
  let F := centeredCoefficients f
  have adeg : a.natDegree≤2 := (natDegree_C_mul_le _ _).trans (centeredCoefficients_degree alpha)
  have qdeg : D.natDegree≤3 := centeredCoefficients_degree q
  have fdeg : F.natDegree≤1 := centeredCoefficients_degree f
  have Dread (i : Fin s) : coeffEval A 2 alpha i=a₀+a₁*nodes A i+a₂*(nodes A i)^2 := by
    simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree]
    norm_num [alpha,Fin.sum_univ_succ]; ring
  have curve : ∀ v∈S, (centeredQuartic K).eval v.1-a.eval v.1*v.2-(8*B)*v.2^2=0 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show v∈Finset.univ.image P from hv)
    simp only [P,a,eval_mul,eval_C,shiftedQuartic_read,centeredCoefficients_read,Dread]
    have t := four i
    change gauss (nodes A i)=z i*(a₀+a₁*nodes A i+a₂*(nodes A i)^2+B*z i) at t
    linear_combination 8*t
  have other : ∀ v∈S, (centeredCubic K).eval v.1-D.eval v.1*v.2-F.eval v.1*v.2^2=0 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show v∈Finset.univ.image P from hv)
    simp only [P,D,F,shiftedCubic_read,centeredCoefficients_read]
    linear_combination three i

  have e := two_midpoint_pairs_from_six_reflected S sample ten included count
    (centeredQuartic K) (centeredCubic K) a D F (8*B) (D.eval 0) (q 2+(3/2)*q 3) (F.eval 0)
    (centeredQuartic_degree K) (centeredCubic_degree K) adeg qdeg fdeg
    (centeredTraces_coprime K) (centeredQuartic_squarefree K) curve other reflection nzSample
    (fun x => (centered_trace_reflection K x).2) (centeredCubicFit_even q) (centeredAffineFit_even f)
  let M := Finset.univ.filter (fun i : Fin s => nodes A i=1/2)
  have em : S.filter (fun v => 0=v.1)=M.image P := by
    ext v
    constructor
    · intro hv
      obtain ⟨vm,zero⟩ := Finset.mem_filter.mp hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show v∈Finset.univ.image P from vm)
      change 0=nodes A i-1/2 at zero
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_eq_zero.mp zero.symm⟩,rfl⟩
    · intro hv
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp hv
      have ei := (Finset.mem_filter.mp (show i∈M from im)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
      change 0=nodes A i-1/2
      rw [ei,sub_self]
  rw [em,Finset.card_image_of_injOn inj.injOn] at e
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre
