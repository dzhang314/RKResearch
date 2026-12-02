module

public import ERK12WidthEighteenCyclicRankTwoQuartic
public import RKCert.ReviewedNative.MergeEqualRows

@[expose] public section

/-! # The first two nonorigin stages are literal quiet raw core sites -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem strict_width_eighteen_no_zero_nonorigin_row
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {i : Fin 18} (later : 0 < i) (zero : ∀ j,A i j=0) : False := by
  have eq (j : Fin 18) : A 0 j=A i j := (strict 0 j (Fin.zero_le _)).trans (zero j).symm
  obtain ⟨D,w,st,h⟩ := exists_merge_equal_rows (n:=17) strict ho later eq
  exact (by decide : ¬18≤17) (h.erk_order_twelve_stages_field st)

omit [CharZero K] in
private theorem strict_second_forward_row
    (strict : ∀ i j,i≤j → A i j=0) (u : Fin 18→K) :
    mat A u 1=A 1 0*u 0 := by
  change (∑ j : Fin 18,A 1 j*u j)=_
  rw [Fin.sum_univ_succ]
  have clear : (∑ j : Fin 17,A 1 j.succ*u j.succ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [strict _ _ (by change 1≤j.val+1; omega),zero_mul]
  rw [clear,add_zero]

omit [CharZero K] in
private theorem strict_third_forward_row
    (strict : ∀ i j,i≤j → A i j=0) (u : Fin 18→K) :
    mat A u 2=A 2 0*u 0+A 2 1*u 1 := by
  change (∑ j : Fin 18,A 2 j*u j)=_
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have clear : (∑ j : Fin 16,A 2 j.succ.succ*u j.succ.succ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [strict _ _ (by change 2≤j.val+1+1; omega),zero_mul]
  rw [clear,add_zero] <;> rfl

/-- The literal second and third stages of a cyclic length-two
minimum-sextic tableau are both in the quiet raw core. The
zero-abscissa degeneracies would be genuine literal duplicates
of the origin, removable at true ordinary order twelve. -/
theorem actual_minimum_cyclic_rank_two_opening_core
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A 2 U w) :
    b 1=0 ∧ firstSeed A b 1=0 ∧ b 2=0 ∧ firstSeed A b 2=0 := by
  let c := nodes A
  let q := monomialStageDefect A 1
  let a := cyclicInternalNullWeights A b
  have F3 := actual_minimum_rank_two_cubic_core strict ho f6 H
  obtain ⟨mask,_⟩ := actual_minimum_cyclic_literal_core strict ho f6 nonaligned noEigen escape H
  have hq : q∈zeroSpace A 2 := monomialStageDefect_mem A 1
  have qU : q∈U := F3 (zeroSpace_mono A (by decide : 2≤3) hq)
  have aqU : mat A q∈U := F3 (mat_zeroSpace ho 2 (by decide) hq)
  have off (v : Fin 18→K) (hv : v∈U) (i : Fin 18) (nz : a i≠0) : v i=0 := by
    rw [mask] at hv
    exact (mul_eq_zero.mp (mem_ghostSpace.mp hv i)).resolve_left nz
  have row0 (v : Fin 18→K) : mat A v 0=0 := by
    change (∑ j : Fin 18,A 0 j*v j)=0
    exact Finset.sum_eq_zero (fun j _=>by rw [strict _ _ (Fin.zero_le j),zero_mul])
  have c0 : c 0=0 := row0 1
  have c1 : c 1=A 1 0 := by
    change mat A (1:Fin 18→K) 1=_
    rw [strict_second_forward_row strict,Pi.one_apply,mul_one]
  have c2 : c 2=A 2 0+A 2 1 := by
    change mat A (1:Fin 18→K) 2=_
    rw [strict_third_forward_row strict,Pi.one_apply,Pi.one_apply,mul_one,mul_one]
  have seed (i : Fin 18) : q i=2*mat A c i-(c i)^2 := by
    simp [q,monomialStageDefect,pow_one,mat_apply,c]
  have q0 : q 0=0 := by simp [seed,row0,c0]
  have firstClock : c 1≠0 := by
    intro h
    apply strict_width_eighteen_no_zero_nonorigin_row strict ho (i:=1) (by decide)
    intro j
    by_cases z : j=0
    · rw [z,←c1,h]
    · exact strict _ _ (by change 1≤j.val; have n : j.val≠0:=fun e=>z (Fin.ext e); omega)
  have q1 : q 1= -(c 1)^2 := by
    rw [seed,strict_second_forward_row strict,c0,mul_zero,mul_zero,zero_sub]
  have q1n : q 1≠0 := by rw [q1]; exact neg_ne_zero.mpr (pow_ne_zero 2 firstClock)
  have a1 : a 1=0 := by by_contra nz; exact q1n (off q qU 1 nz)
  have a2 : a 2=0 := by
    by_contra nz
    have q2 : q 2=0 := off q qU 2 nz
    have abr : mat A q 2=0 := off _ aqU 2 nz
    rw [strict_third_forward_row strict,q0,mul_zero,zero_add] at abr
    have noEdge : A 2 1=0 := (mul_eq_zero.mp abr).resolve_right q1n
    have ac : mat A c 2=0 := by
      rw [strict_third_forward_row strict,c0,noEdge,mul_zero,zero_mul,add_zero]
    rw [seed,ac,mul_zero,zero_sub,neg_eq_zero] at q2
    have clock : c 2=0 := by by_contra non; exact pow_ne_zero 2 non q2
    have originEdge : A 2 0=0 := by rwa [c2,noEdge,add_zero] at clock
    apply strict_width_eighteen_no_zero_nonorigin_row strict ho (i:=2) (by decide)
    intro j
    by_cases z : j=0
    · rwa [z]
    · by_cases y : j=1
      · rwa [y]
      · exact strict _ _ (by
          change 2≤j.val
          have n0 : j.val≠0 := fun e=>z (Fin.ext e)
          have n1 : j.val≠1 := fun e=>y (Fin.ext e)
          omega)
  have n1 := (cyclic_internal_null_weights_zero (A:=A) (b:=b) 1).mp a1
  have n2 := (cyclic_internal_null_weights_zero (A:=A) (b:=b) 2).mp a2
  exact ⟨n1.2.1,n1.2.2,n2.2.1,n2.2.2⟩

#print axioms actual_minimum_cyclic_rank_two_opening_core

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
