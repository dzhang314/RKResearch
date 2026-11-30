module

public import LowHeadLiteral
public import DecoderSemantics

@[expose] public section

namespace ERKPhysical.HeadBasis
open Cards ClockMesh ERK11ClockDecoder ERK11HeadNumerators Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem intRep (cs : List Int) :
    RList (integerRef cs) (cs.map fun n => (n:ℝ)) := by
  induction cs with
  | nil => exact .nil
  | cons a as ih =>
    exact .cons (by simpa [arRef,arReal] using literal_rep a 1) ih

private theorem sourcePoly (i j : Nat) (hi : i < 7) (hj : j < 5) (x : ℝ) :
    ev arReal x ((NumCs[i]!)[j]!.map fun n => (n:ℝ))=rawNum x i j ∧
      ev arReal x ((DenCs[i]!)[j]!.map fun n => (n:ℝ))=rawDen x i j := by
  have ri : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  have rj : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  rcases ri with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases rj with rfl|rfl|rfl|rfl|rfl <;>
    constructor <;>
    norm_num [NumCs,DenCs,ev,arReal,rawNum,rawDen] <;> ring

private theorem rawRef (i : Nat) (hi : i < 7) :
    (List.range 5).all (fun j => decide (sourceCoefficient i j=some (rawBIds[i]!)[j+1]!))=true := by
  have ri : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases ri with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact raw_gate_0
  · exact raw_gate_1
  · exact raw_gate_2
  · exact raw_gate_3
  · exact raw_gate_4
  · exact raw_gate_5
  · exact raw_gate_6

private theorem rawCoeff (i j : Nat) (hi : i < 7) (hj : j < 5) :
    v ((rawBIds[i]!)[j+1]!)=coefficient (v wAddr) Inv.inv i j := by
  have e := _root_.of_decide_eq_true (memberTrue (rawRef i hi) hj)
  have hn := evRep (immediate wAddr) (intRep ((NumCs[i]!)[j]!))
  have hd := evRep (immediate wAddr) (intRep ((DenCs[i]!)[j]!))
  obtain ⟨a,b⟩ := sourcePoly i j hi hj (v wAddr)
  rw [a] at hn
  rw [b] at hd
  simpa [coefficient,div_eq_mul_inv] using (divRep hn hd) _ e

private theorem mixCoeff (i k : Nat) (hi : i < 7) (hk : k < 6) :
    v ((mixBIds[i]!)[k]!)=mix (v mixAddr) (fun j=>v ((rawBIds[j]!)[k]!)) i := by
  have hi0:=memberTrue mixed_gate hi
  have he:=_root_.of_decide_eq_true (memberTrue hi0 hk)
  by_cases h5 : i=5
  · simp only [mixedCoefficient,h5,if_pos] at he
    simp only [mix,h5,if_pos]
    exact subRep (immediate _) (mul_rep (immediate _) (immediate _)) _ he
  · by_cases h6 : i=6
    · simp only [mixedCoefficient,h5,h6,if_neg,if_pos] at he
      simp only [mix,h5,h6,if_neg,if_pos]
      have h1 : Represents (some oneAddr) (1:ℝ) := by
        have f : v oneAddr=1 := by exact_mod_cast literal_V (i:=oneAddr) 1 (by decide +kernel) (by decide +kernel)
        rw [←f]
        exact immediate _
      exact mul_rep (add_rep h1 (immediate _)) (immediate _) _ he
    · simp only [mixedCoefficient,h5,h6,if_neg] at he
      simpa [mix,h5,h6] using congrArg v (Option.some.inj he).symm

private theorem mixCoeff0 (i : Nat) (hi : i < 7) :
    v ((mixBIds[i]!)[0]!)=0 := by
  have check : (List.range 7).all (fun j=>decide ((mixBIds[j]!)[0]! = zeroId))=true :=
    by decide +kernel
  rw [_root_.of_decide_eq_true (memberTrue check hi),zero_V]

private theorem mixCoeff_succ (i j : Nat) (hi : i < 7) (hj : j < 5) :
    v ((mixBIds[i]!)[j+1]!) =
      mix (v mixAddr) (fun k=>coefficient (v wAddr) Inv.inv k j) i := by
  rw [mixCoeff i (j+1) hi (by omega)]
  unfold mix
  by_cases h5 : i=5
  · simp [h5,rawCoeff 5 j (by decide) hj,rawCoeff 6 j (by decide) hj]
  · by_cases h6 : i=6
    · simp [h5,h6,rawCoeff 6 j (by decide) hj]
    · simp [h5,h6,rawCoeff i j hi hj]

private theorem derivCoeff (i j : Nat) (hi : i < 7) (hj : j < 5) :
    v ((derivBIds[i]!)[j]!)=((j+1:Nat):ℝ)*v ((mixBIds[i]!)[j+1]!) := by
  have hh:=memberTrue deriv_gate hi
  have he:=_root_.of_decide_eq_true (memberTrue hh hj)
  have hr : Represents (arRef.lit (j+1) 1) (((j+1:Nat):ℝ)) := by
    simpa [arRef,arReal] using literal_rep ((j:ℤ)+1) 1
  exact mul_rep hr (immediate _) _ he

private theorem BList (i : Nat) (hi : i < 7) :
    (mixBIds[i]!).toList.map v =
    [v (mixBIds[i]!)[0]!,v (mixBIds[i]!)[1]!,v (mixBIds[i]!)[2]!,
      v (mixBIds[i]!)[3]!,v (mixBIds[i]!)[4]!,v (mixBIds[i]!)[5]!] := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem DList (i : Nat) (hi : i < 7) :
    (derivBIds[i]!).toList.map v =
    [v (derivBIds[i]!)[0]!,v (derivBIds[i]!)[1]!,v (derivBIds[i]!)[2]!,
      v (derivBIds[i]!)[3]!,v (derivBIds[i]!)[4]!] := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl



noncomputable def denB : ℝ := valP W dB

private theorem decoderScale_NZ : decoderScale W≠0 := by
  have hw : 0 < W := sourceW_bounds.1
  have h1 : W < 1 := sourceW_bounds.2
  unfold decoderScale
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hw))
      (sub_ne_zero.mpr (by linarith))) (sub_ne_zero.mpr (by linarith))

theorem denBFormula : denB=decoderScale W*mD := by
  norm_num [denB,dB,valP,decoderScale,mD] <;> ring

theorem denB_NZ : denB≠0 := by
  rw [denBFormula]
  exact mul_ne_zero decoderScale_NZ mD_NZ

private theorem rawClear (i j : Nat) (hi : i < 7) (hj : j < 5) :
    decoderScale W*coefficient W Inv.inv i j=rawCleared W i j := by
  have hi' : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  have hj' : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  have ones : decoderScale W=rawQuot W i j*rawDen W i j ∧
      rawCleared W i j=rawQuot W i j*rawNum W i j := by
    rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hj' with rfl|rfl|rfl|rfl|rfl <;>
      constructor <;> simp only [decoderScale,rawDen,rawNum,rawCleared,rawQuot] <;> ring
  have non : rawDen W i j≠0 := by
    intro zz
    rw [zz,mul_zero] at ones
    exact decoderScale_NZ ones.1
  rw [ones.1,ones.2,coefficient]
  field_simp [non] <;> ring

private theorem integerMix (i j : Nat) (hi : i < 7) (hj : j < 5) :
    valP W (decTap (j+1) i)=
      if i=5 then mD*rawCleared W 5 j-mN*rawCleared W 6 j
      else if i=6 then (mD+mN)*rawCleared W 6 j
      else mD*rawCleared W i j := by
  have hi' : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  have hj' : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hj' with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [valP,decTap,Bdata,rawCleared,mD,mN] <;> ring

theorem actualDecoderCoefficient (i k : Nat) (hi : i < 7) (hk : k < 6) :
    valP W (decTap k i)=denB*v ((mixBIds[i]!)[k]!) := by
  cases k with
  | zero =>
    rw [mixCoeff0 i hi,mul_zero]
    have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  | succ j =>
    have hj : j < 5 := by omega
    rw [integerMix i j hi hj,denBFormula,mixCoeff_succ i j hi hj]
    by_cases i5 : i=5
    · subst i
      simp only [mix,if_pos rfl,if_true]
      rw [←rawClear 5 j (by decide) hj,←rawClear 6 j (by decide) hj,←m_mul]
      simp only [W] <;> ring
    · by_cases i6 : i=6
      · subst i
        simp [mix]
        rw [←rawClear 6 j (by decide) hj,←m_mul]
        simp only [W] <;> ring
      · simp only [i5,i6,if_false,mix]
        rw [←rawClear i j hi hj]
        simp only [W] <;> ring

theorem actualBPolynomial (i : Nat) (x : ℝ) (hi : i < 7) :
    denB*BReal i x =
      ERK11HeadNumerators.rsum 6 (fun k=>valP W (decTap k i)*x^k) := by
  rw [BReal,BList i hi]
  simp only [ev,arReal,ERK11HeadNumerators.rsum,
    actualDecoderCoefficient i 0 hi (by decide),
    actualDecoderCoefficient i 1 hi (by decide),
    actualDecoderCoefficient i 2 hi (by decide),
    actualDecoderCoefficient i 3 hi (by decide),
    actualDecoderCoefficient i 4 hi (by decide),
    actualDecoderCoefficient i 5 hi (by decide)]
  norm_num <;> ring

theorem actualDPolynomial (i : Nat) (x : ℝ) (hi : i < 7) :
    denB*DReal i x =
      ERK11HeadNumerators.rsum 5 (fun k=>((k+1:ℕ):ℝ)*valP W (decTap (k+1) i)*x^k) := by
  rw [DReal,DList i hi]
  simp only [ev,arReal,ERK11HeadNumerators.rsum,
    derivCoeff i 0 hi (by decide),derivCoeff i 1 hi (by decide),
    derivCoeff i 2 hi (by decide),derivCoeff i 3 hi (by decide),derivCoeff i 4 hi (by decide),
    actualDecoderCoefficient i 1 hi (by decide),
    actualDecoderCoefficient i 2 hi (by decide),
    actualDecoderCoefficient i 3 hi (by decide),
    actualDecoderCoefficient i 4 hi (by decide),
    actualDecoderCoefficient i 5 hi (by decide)]
  norm_num <;> ring

#print axioms actualDecoderCoefficient
#print axioms actualBPolynomial
#print axioms actualDPolynomial
end ERKPhysical.HeadBasis
