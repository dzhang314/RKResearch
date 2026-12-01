module
public import ERK12WidthEighteenVisibleExactCore
public import ERKNativeFiniteClockFactors

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The literal product of distinct h-active raw reflected clock
factors, applied to the original quadratic adjoint. No compressed
weights or reflected-tableau order are implicit. -/
def sharpVisibleFactoredH (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) (i : Fin 18) : K :=
  (finiteClockFactors (sharpRawHClockSites A b)).eval (reflectedClock A i)*quadraticSeed A b i

omit [CharZero K] in
theorem sharp_visible_factored_h_sites :
    weightedSites (reflectedClock A) (sharpVisibleFactoredH A b)=
      weightedSites (reflectedClock A) (quadraticSeed A b) \ sharpRawHClockSites A b := by
  ext x
  rw [Finset.mem_sdiff,mem_weightedSites,mem_weightedSites]
  constructor
  · rintro ⟨i,nz,eq⟩
    obtain ⟨factor,h⟩ := mul_ne_zero_iff.mp (show
      (finiteClockFactors (sharpRawHClockSites A b)).eval (reflectedClock A i)*
        quadraticSeed A b i ≠ 0 from nz)
    refine ⟨⟨i,h,eq⟩,fun raw=>factor ?_⟩
    rw [eq,finite_clock_factors_eval_zero _ raw]
  · rintro ⟨⟨i,h,eq⟩,off⟩
    refine ⟨i,?_,eq⟩
    unfold sharpVisibleFactoredH
    rw [eq]
    exact mul_ne_zero (finite_clock_factors_eval_nonzero _ off) h

/-- Every true quintic weighted read is a genuine polynomial in
the reflected clock, with all active zero-output clock factors
paid separately, even when there is an equally labeled live peer. -/
theorem actual_sharp_weighted_quintic_in_factored_band
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (cap : (sharpRawHClockSites A b).card ≤ 3) :
    (zeroSpace A 5).map (diag b) ≤
      weightedBand (reflectedClock A) (sharpVisibleFactoredH A b) (4-(sharpRawHClockSites A b).card) := by
  let S := sharpRawHClockSites A b
  let y := reflectedClock A
  let h := quadraticSeed A b
  rintro _ ⟨v,vF,rfl⟩
  have paid := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem vF)
  rw [(actual_sharp_reverse_h_band strict ho f6).2.1] at paid
  obtain ⟨P,pD,rep⟩ := mem_weightedBand.mp paid
  have p3 : P.natDegree ≤ 3 := by
    by_cases z : P=0
    · simp [z]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt z).mpr pD)
  have vanish (x : K) (xm : x ∈ S) : P.eval x=0 := by
    change x ∈ sharpRawHClockSites A b at xm
    rw [←actual_raw_h_sites_eq_masked] at xm
    obtain ⟨i,hi,eq⟩ := mem_weightedSites.mp xm
    have raw : b i=0 := by
      by_contra hb
      exact hi (by simp [sharpMaskedH,ghostRestrictRow,hb])
    have active : h i ≠ 0 := by simpa [sharpMaskedH,ghostRestrictRow,raw,h] using hi
    have mm := congrFun rep i
    rw [weightedEval_apply,diag_apply] at mm
    change P.eval (y i)*h i=b i*v i at mm
    change y i=x at eq
    rw [eq,raw,zero_mul] at mm
    exact (mul_eq_zero.mp mm).resolve_right active
  have room : P.natDegree ≤ S.card+(3-S.card) := by
    change S.card ≤ 3 at cap
    omega
  obtain ⟨Q,qD,fac⟩ := finite_clock_factors_divide_paid_polynomial S P room vanish
  have dq : Q.natDegree < 4-S.card := by
    change S.card ≤ 3 at cap
    omega
  refine mem_weightedBand.mpr ⟨Q,degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr dq),?_⟩
  rw [fac] at rep
  ext i
  have rd := congrFun rep i
  simp only [weightedEval_apply,eval_mul,sharpVisibleFactoredH] at rd ⊢
  change Q.eval (y i)*((finiteClockFactors S).eval (y i)*h i)=b i*v i
  change ((finiteClockFactors S).eval (y i)*Q.eval (y i))*h i=b i*v i at rd
  rw [←rd]
  ac_rfl

/-- When the visible quintic rank fills the masked adjoint dimension,
the above inclusion is exact in the original physical coordinates. -/
theorem actual_sharp_weighted_quintic_factored_band_eq
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (cap : (sharpRawHClockSites A b).card ≤ 3)
    (full : finrank K ((zeroSpace A 5).map (diag b))=4-(sharpRawHClockSites A b).card) :
    (zeroSpace A 5).map (diag b)=
      weightedBand (reflectedClock A) (sharpVisibleFactoredH A b) (4-(sharpRawHClockSites A b).card) := by
  apply Submodule.eq_of_le_of_finrank_le
    (actual_sharp_weighted_quintic_in_factored_band strict ho f6 cap)
  rw [weightedBand_rank_min,full]
  exact min_le_left _ _

#print axioms sharp_visible_factored_h_sites
#print axioms actual_sharp_weighted_quintic_in_factored_band
#print axioms actual_sharp_weighted_quintic_factored_band_eq
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
