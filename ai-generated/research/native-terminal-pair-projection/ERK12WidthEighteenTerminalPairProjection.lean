module

public import ERK12WidthEighteenTerminalPairCrop
public import ERK12WidthEighteenEigenAdvance
public import ERK12WidthEighteenCyclicFlag
public import ERK12WidthEighteenProtectedSuccessors

@[expose] public section

/-! # The paid terminal pair forces an actual terminal-only projection -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.Endpoint.WeightedClock RKCert.Endpoint

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The known ordinary-11 floor used only as a scoped external input. -/
abbrev OrdinaryElevenNoWidthSixteen (K : Type*) [Field K] : Prop :=
  ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
    (∀ i j, i ≤ j → T i j=0) → HasOrder 11 T w → False

/-- The actual grade-nine annihilator, on the literal final two
physical positions, contains a row that reads only the latter. -/
theorem actual_width_eighteen_nonunit_terminal_projection
    (floor11 : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (nonunit : reflectedClock A (Fin.last 17)≠0) :
    ∃ r ∈ annih (treeSpace A 9), r penultimate18=0 ∧ r (Fin.last 17)≠0 := by
  classical
  let V := treeSpace A 9
  let a := penultimate18
  let t := Fin.last 17
  have noSame : t≠a := by decide
  by_contra absent
  have implies {r : Fin 18 → K} (hr : r∈annih V) (za : r a=0) : r t=0 := by
    by_contra nz
    exact absent ⟨r,hr,za,nz⟩
  have off (i : Fin 18) (early : i.val<16) : i≠a ∧ i≠t := by
    constructor
    · intro eq
      have ee := congrArg Fin.val eq
      change i.val=16 at ee
      omega
    · intro eq
      have ee := congrArg Fin.val eq
      change i.val=17 at ee
      omega
  by_cases seen : ∃ d ∈ annih V, d a≠0
  · obtain ⟨d,hd,nz⟩ := seen
    let v := d a • coordinate (K:=K) t - d t • coordinate a
    have kill (w : Fin 18 → K) (hw : w∈annih V) : row w v=0 := by
      let z := d a • w - w a • d
      have hz : z∈annih V := (annih V).sub_mem ((annih V).smul_mem _ hw)
        ((annih V).smul_mem _ hd)
      have za : z a=0 := by simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,sub_self]
      have zt := implies hz za
      simpa only [z,v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_smul,row_coordinate,mul_comm]
        using zt
    have vv : v∈V := by
      rw [←annih_annih V]
      apply mem_annih.mpr
      intro w hw
      simpa only [row_apply,dotProduct_comm] using kill w hw
    have before (i : Fin 18) (early : i.val<16) : v i=0 := by
      obtain ⟨ia,it⟩ := off i early
      simp [v,coordinate,ia,it]
    have vt : v t≠0 := by simpa [v,coordinate,noSame] using nz
    exact actual_width_eighteen_paid_terminal_pair_false floor11 strict ho nonunit vv before vt
  · have v0 : coordinate (K:=K) t∈V := by
      apply coordinate_mem_of_annih_zero
      intro w hw
      have za : w a=0 := by
        by_contra n
        exact seen ⟨w,hw,n⟩
      exact implies hw za
    have before (i : Fin 18) (early : i.val<16) : coordinate (K:=K) t i=0 :=
      by simp [coordinate,(off i early).2]
    have vt : coordinate (K:=K) t t≠0 := by simp [coordinate]
    exact actual_width_eighteen_paid_terminal_pair_false floor11 strict ho nonunit v0 before vt

/-- Actual nonunit terminal and nonzero penultimate first residual:
the physical last two abscissae are distinct in the cyclic chart.
No clock ordering or weight of the penultimate stage is assumed. -/
theorem actual_minimum_cyclic_nonunit_last_two_abscissae_distinct
    (floor11 : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ x : K, diag (reflectedClock A) (firstSeed A b)≠x • firstSeed A b)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A))≤back A b 1)
    (nonunit : reflectedClock A (Fin.last 17)≠0)
    (beforeActive : firstSeed A b penultimate18≠0) :
    nodes A penultimate18≠nodes A (Fin.last 17) := by
  obtain ⟨r,hr,za,zt⟩ := actual_width_eighteen_nonunit_terminal_projection
    floor11 strict ho nonunit
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have B := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
  rw [←T.backOne,B 1 (by decide)] at hr
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hr
  intro same
  have y : reflectedClock A penultimate18=reflectedClock A (Fin.last 17) := by
    simp [reflectedClock,same]
  rw [weightedEval_apply,y] at za
  have z := (mul_eq_zero.mp za).resolve_right beforeActive
  rw [weightedEval_apply,z,zero_mul] at zt
  exact zt rfl

/-- In the localized first-row case, an actually active penultimate
first residual and nonunit terminal force a genuine nonzero tap from
penultimate to last, not just influence through an indirect path. -/
theorem actual_minimum_one_clock_nonunit_penultimate_tap_ne_zero
    (floor11 : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (x : K) (localAt : ∀ i, firstSeed A b i≠0 → nodes A i=x)
    (nonunit : reflectedClock A (Fin.last 17)≠0)
    (beforeActive : firstSeed A b penultimate18≠0) :
    A (Fin.last 17) penultimate18≠0 := by
  let u := firstSeed A b
  let w := mat A.transpose u
  obtain ⟨r,hr,za,zt⟩ := actual_width_eighteen_nonunit_terminal_projection
    floor11 strict ho nonunit
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have shape : back A b 1=K ∙ u ⊔ K ∙ w :=
    (actual_minimum_nonaligned_one_clock_advance strict ho f6 nonaligned x localAt).2
  rw [←T.backOne,shape] at hr
  obtain ⟨_,hu,_,hw,eq⟩ := Submodule.mem_sup.mp hr
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  intro no
  have wa : w penultimate18=0 := by
    rw [show w=mat A.transpose (firstSeed A b) from rfl,mat_transpose_penultimate strict,no,zero_mul]
  have wt : w (Fin.last 17)=0 := mat_transpose_last strict _
  have az : a*u penultimate18=0 := by
    have e := congrFun eq penultimate18
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wa,mul_zero,add_zero,za] using e
  have ac := (mul_eq_zero.mp az).resolve_right beforeActive
  have e := congrFun eq (Fin.last 17)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ac,wt,zero_mul,mul_zero,add_zero] at e
  exact zt e.symm

#print axioms actual_width_eighteen_nonunit_terminal_projection
#print axioms actual_minimum_cyclic_nonunit_last_two_abscissae_distinct
#print axioms actual_minimum_one_clock_nonunit_penultimate_tap_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
