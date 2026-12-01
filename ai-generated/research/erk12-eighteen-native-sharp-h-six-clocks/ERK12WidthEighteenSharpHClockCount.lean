module
public import ERK12WidthEighteenFiveHClockPools
public import ERK12WidthEighteenSharpNumericalBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem pool_scaled_by_fibre_read {s : ℕ} {h y v w : Fin s→K} {x a : K}
    (read : ∀ i,y i=x→v i=a*w i) :
    clockCharge h y v x=a*clockCharge h y w x := by
  have atom : clockPart y x v=a • clockPart y x w := by
    funext i
    by_cases atX : y i=x
    · simp only [clockPart,ite_eq_left atX,Pi.smul_apply,smul_eq_mul,read i atX]
    · simp only [clockPart,ite_eq_right atX,Pi.smul_apply,smul_eq_mul,mul_zero]
  rw [clockCharge,atom,map_smul,smul_eq_mul]
  rfl

omit [CharZero K] in
private theorem coefficient_fibre_agreement {a : Fin 7→K} {i j : Fin 18}
    (e : reflectedClock A i=reflectedClock A j) :
    coeffEval A 6 a i=coeffEval A 6 a j := by
  change (1:K)-nodes A i=1-nodes A j at e
  have c : nodes A i=nodes A j := by linear_combination -e
  simp only [coeffEval_apply,normTree_clockTree,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c]

omit [CharZero K] in
private theorem paid_probe_clock_part (v : Fin 18→K) (x : K) (n : ℕ) :
    probe A b n (clockPart (reflectedClock A) x v)=(1-x)^n*clockCharge b (reflectedClock A) v x := by
  simp only [probe,clockCharge,row_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases atX : reflectedClock A i=x
  · change (1:K)-nodes A i=x at atX
    have cc : nodes A i=1-x := by linear_combination -atX
    have on : reflectedClock A i=x := atX
    simp only [clockPart,ite_eq_left on,cc]
    ring
  · simp only [clockPart,ite_eq_right atX,mul_zero]

/-- The full sharp original quadratic adjoint must see at least
six distinct physical labels. The proof does not assume the
quintic is visible: at five labels every localized true quintic
would land in its own one-step forward clock spread. -/
theorem actual_sharp_full_h_six_clocks
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    6 ≤ (weightedSites (reflectedClock A) (quadraticSeed A b)).card := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let E := sharpNumericalBase A
  let S := sharpForwardClockSpread A
  let W := (weightedEval y h).range
  by_contra tooSmall
  have upper : (weightedSites y h).card ≤ 5 := by
    change ¬6 ≤ (weightedSites y h).card at tooSmall
    omega
  have lower : 5 ≤ (weightedSites y h).card := (actual_sharp_reverse_h_band strict ho f6).2.2
  obtain ⟨first,quintic⟩ := actual_sharp_five_h_clock_pools strict ho f6 upper
  obtain ⟨included,dim,inter⟩ := actual_sharp_numerical_base_exact strict ho f6
  have base_ann : E ≤ annih W := by
    apply sup_le
    · rintro _ ⟨a,rfl⟩
      apply clockPools_zero_iff_annih_full_weighted.mp
      intro x
      by_cases label : ∃ i : Fin 18,y i=x
      · obtain ⟨i,atX⟩ := label
        have eq := pool_scaled_by_fibre_read (h:=h) (y:=y) (w:=(1:Fin 18→K))
          (x:=x) (a:=coeffEval A 6 a i) (v:=coeffEval A 6 a) (fun j jj=>by
            simp only [Pi.one_apply,mul_one]
            exact coefficient_fibre_agreement (show y j=y i from jj.trans atX.symm))
        rw [eq,first x,mul_zero]
      · simp only [clockCharge,row_apply,dotProduct]
        apply Finset.sum_eq_zero
        intro j _
        simp only [clockPart,ite_eq_right (fun yes=>label ⟨j,yes⟩),mul_zero]
    · apply sup_le
      · exact fun v hv=>clockPools_zero_iff_annih_full_weighted.mp (quintic v hv)
      · rintro _ ⟨v,hv,rfl⟩
        apply clockPools_zero_iff_annih_full_weighted.mp
        intro x
        have e := pool_scaled_by_fibre_read (h:=h) (y:=y) (w:=v) (x:=x) (a:=1-x)
          (v:=diag (nodes A) v) (fun j atX=>by
            change (1:K)-nodes A j=x at atX
            have cc : nodes A j=1-x := by linear_combination -atX
            rw [diag_apply,cc])
        rw [e,quintic v hv x,mul_zero]
  have Wrank : finrank K W=5 := by
    change finrank K (weightedEval y h).range=5
    rw [←weightedBand_eq_range y h 5 upper]
    exact weightedBand_rank _ _ _ lower
  have mr := finrank_annih W
  rw [Wrank,Fintype.card_fin] at mr
  have exactBase : E=annih W :=
    Submodule.eq_of_le_of_finrank_le base_ann (by change finrank K E=13 at dim; omega)
  have stableW : W.map (diag y) ≤ W := by
    rintro _ ⟨v,hv,rfl⟩
    exact weighted_range_clock y h hv
  have stableE : E.map (diag y) ≤ E := by
    rw [exactBase]
    exact annih_map_diag (Submodule.map_le_iff_le_comap.mp stableW)
  have loc (v : Fin 18→K) (vF : v ∈ zeroSpace A 5) (x : K) : clockPart y x v ∈ S := by
    have base : v ∈ E := (show S ≤ E from le_sup_right) ((show zeroSpace A 5 ≤ S from le_sup_left) vF)
    have localBase : clockPart y x v ∈ E :=
      clockPart_mem (fun _ hv=>stableE (Submodule.mem_map_of_mem hv)) base x
    have anchor : clockPart y x v 0=0 := by
      simp only [clockPart,show v 0=0 from origin_zeroSpace strict 5 vF,ite_self]
    have paid : clockPart y x v ∈ zeroSpace A 6 := by
      apply origin_paid_probes_pure strict ho (q:=6) (by decide) (by decide) (included localBase) anchor
      intro n _
      rw [paid_probe_clock_part,actual_sharp_five_h_ordinary_quintic_pools strict ho f6 upper vF x,mul_zero]
    change clockPart y x v∈sharpForwardClockSpread A
    rw [←inter]
    exact Submodule.mem_inf.mpr ⟨localBase,paid⟩
  have twice (v : Fin 18→K) (vF : v ∈ zeroSpace A 5) :
      diag (nodes A) (diag (nodes A) v) ∈ S := by
    let J := (Finset.univ : Finset (Fin 18)).image y
    have sum : (∑ a ∈ J, (1-a)^2 • clockPart y a v)=diag (nodes A) (diag (nodes A) v) := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single (y i)]
      · have yi : 1-y i=nodes A i := by change 1-(1-nodes A i)=nodes A i; ring
        simp only [clockPart,ite_true,yi,diag_apply]
        ring
      · intro a _ off
        simp only [clockPart,ite_eq_right (Ne.symm off),mul_zero]
      · intro off
        exact (off (Finset.mem_image_of_mem y (Finset.mem_univ i))).elim
    rw [←sum]
    exact S.sum_mem (fun a _=>S.smul_mem _ (loc v vF a))
  apply (actual_sharp_spill_spread_frame strict ho f6).2.2
  rintro _ ⟨v,vS,rfl⟩
  obtain ⟨u,uF,_,⟨w,wF,rfl⟩,rfl⟩ := Submodule.mem_sup.mp vS
  rw [map_add]
  exact S.add_mem ((show (zeroSpace A 5).map (diag (nodes A)) ≤ S from le_sup_right)
    (Submodule.mem_map_of_mem uF)) (twice w wF)

#print axioms actual_sharp_full_h_six_clocks
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
