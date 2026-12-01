module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11MomentBasis
public import ERK12WidthEighteenMinimumLiteralRawEightCut11PureSevenProfile

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b v : Fin 18→K}

private theorem raw_eight_one_cardinal_column
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {x : K} (root : originalLobattoClockD x=0) :
    rawEightOffUnitProfile A b (cardinalInput x)=
      (cardinalInput x).eval x • originalAllowedBlockColumn A b x := by
  classical
  have xS : x∈originalOffUnitSignedScores A b :=
    ((actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).2 x).mpr (Or.inr root)
  rw [raw_eight_offunit_profile_apply,Finset.sum_eq_single_of_mem x xS]
  intro y hy diff
  have ev := actual_raw_eight_cardinal_other_offunit (A:=A) (b:=b) (g:=x) (x:=y)
    strict ho f6 last axis raw root hy diff
  rw [ev,zero_smul]

private theorem raw_eight_tap_of_unopened (strict : ∀ i j,i≤j → A i j=0)
    (x : K) (i : Fin 18) (unopened : ∀ j < i,(j=0 ∨ b j≠0) → nodes A j≠x) :
    mat A (originalAllowedBlockColumn A b x) i=0 := by
  apply original_allowed_block_tap_zero_before (A:=A) (b:=b) (x:=x) (i:=i) strict
  intro j hj
  obtain ⟨ok,same⟩ := mem_originalAllowedClockPool.mp hj
  exact le_of_not_gt (fun pre=>unopened j pre ok same)

private theorem raw_eight_tap_linear_single
    (D : (Fin 18→K) →ₗ[K] (Fin 18→K)) (χ u : Fin 18→K)
    (c z : K) (i : Fin 18) (col : u=c • χ) (no : D χ i=0) :
    D u i-z= -z := by rw [col,map_smul,Pi.smul_apply,smul_eq_mul,no,mul_zero,zero_sub]

private theorem raw_eight_clipped_unopened_cardinal
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {i : Fin 18} {x : K} (root : originalLobattoClockD x=0)
    (unopened : ∀ j < i,(j=0 ∨ b j≠0) → nodes A j≠x) :
    rawEightClippedAdvance A b (cardinalInput x) i=
      -(primitive (cardinalInput x)).eval (nodes A i) := by
  change mat A (rawEightOffUnitProfile A b (cardinalInput x)) i -
      (primitive (cardinalInput x)).eval (nodes A i) = _
  exact raw_eight_tap_linear_single (mat A) (originalAllowedBlockColumn A b x)
    (rawEightOffUnitProfile A b (cardinalInput x)) ((cardinalInput x).eval x)
    ((primitive (cardinalInput x)).eval (nodes A i)) i
    (raw_eight_one_cardinal_column (A:=A) (b:=b) (x:=x) strict ho f6 last axis raw root)
    (raw_eight_tap_of_unopened (A:=A) (b:=b) strict x i unopened)

private theorem raw_eight_neg_weighted_sum (s μ c y : K) (p : Fin 3→K)
    (r : -s=∑ k : Fin 3,(μ*y^k.val*c)*p k) :
    s=-(μ*c)*(∑ k : Fin 3,y^k.val*p k) := by
  calc
    _=-(∑ k : Fin 3,(μ*y^k.val*c)*p k) := by rw [←r,neg_neg]
    _=_ := by
      rw [←Finset.sum_neg_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem raw_eight_resolve_causal (D s μ c y : K) (r p : Fin 3→K)
    (hd : D= -s) (hp : D=∑ k : Fin 3,r k*p k) (hr : ∀ k : Fin 3,r k=μ*y^k.val*c) :
    s=-(μ*c)*(∑ k : Fin 3,y^k.val*p k) :=
  raw_eight_neg_weighted_sum s μ c y p <| hd.symm.trans <| hp.trans <|
    Finset.sum_congr rfl fun k _=>congrArg (fun z : K=>z*p k) (hr k)

/-- Literal causal cardinal read at any allowed output before the
first allowed member of the queried interior pool. The clipped
input still includes its entire original allowed block. -/
theorem actual_raw_eight_cut11_causal_cardinal_correction
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {p : Fin 18→Fin 3→K}
    (profile : ∀ P : K[X],P.natDegree≤5 → ∀ i : Fin 18,i=0 ∨ b i≠0 →
      rawEightClippedAdvance A b P i=∑ k : Fin 3,rawEightOffUnitMoment A b v k.val P*p i k)
    {i : Fin 18} (allowed : i=0 ∨ b i≠0)
    {x : K} (root : originalLobattoClockD x=0)
    (unopened : ∀ j < i,(j=0 ∨ b j≠0) → nodes A j≠x) :
    (primitive (cardinalInput x)).eval (nodes A i)=
      -(originalAllowedBlockMass A b x v*(cardinalInput x).eval x)*
        (∑ k : Fin 3,(1-x)^k.val*p i k) := by
  exact raw_eight_resolve_causal
    (rawEightClippedAdvance A b (cardinalInput x) i) ((primitive (cardinalInput x)).eval (nodes A i))
    (originalAllowedBlockMass A b x v) ((cardinalInput x).eval x) (1-x)
    (fun k : Fin 3=>rawEightOffUnitMoment A b v k.val (cardinalInput x)) (p i)
    (raw_eight_clipped_unopened_cardinal (A:=A) (b:=b) (x:=x) (i:=i)
      strict ho f6 last axis raw root unopened)
    (profile (cardinalInput x) (cardinal_input_degree x) i allowed)
    (fun k=>actual_raw_eight_cardinal_offunit_moment (A:=A) (b:=b) (v:=v) (g:=x)
      strict ho f6 last axis raw root k.val)

#print axioms actual_raw_eight_cut11_causal_cardinal_correction

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
