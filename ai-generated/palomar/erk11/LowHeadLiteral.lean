module

public import HeadNumSemantic
public import HighLeakCode
public import LowSevenNative
public import PrefixRankProfile

@[expose] public section

namespace ERKPhysical.HeadBasis
open Cards ClockMesh ERK11ClockDecoder ERK11HeadNumerators ERKPhysical.PrefixRank ERKEndpoint
open scoped Matrix
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private theorem baseSixEntryRep (w : Ref) (x : ℝ) (hw : Represents w x)
    (j : Nat) (hj:j<6) :
    Represents ((baseSix arRef w)[j]!) ((baseSix arReal x)[j]!) := by
  have e : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (divRep (mul_rep hw (add_rep (subRep (mul_rep (mul_rep (literal_rep (4) 1) hw) hw) (mul_rep (literal_rep (13) 1) hw)) (literal_rep (12) 1))) (literal_rep (12) 1))
  · exact (mul_rep (mul_rep (mul_rep (neg_rep (literal_rep (3) 4)) hw) hw) (subRep hw (literal_rep (2) 1)))
  · exact (divRep (mul_rep (mul_rep hw hw) (subRep hw (literal_rep 1 1))) (literal_rep (3) 1))
  · exact (divRep (mul_rep (mul_rep (mul_rep (neg_rep hw) hw) (subRep hw (literal_rep (3) 1))) (subRep hw (literal_rep 1 1))) (literal_rep (12) 1))
  · exact (divRep (mul_rep (mul_rep (mul_rep hw hw) (subRep hw (literal_rep (2) 1))) (subRep hw (literal_rep 1 1))) (literal_rep (12) 1))
  · exact (literal_rep 0 1)

private theorem baseSixNum (x : ℝ) (j : Nat) (hj:j<6) :
    (baseSix arReal x)[j]! = low6 x j*(12:ℝ)⁻¹ := by
  have e : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [baseSix,arReal,subR,divR,low6] <;> (try ring) <;> simp

private theorem baseSevenEntryRep (w : Ref) (x : ℝ) (hw : Represents w x)
    (j : Nat) (hj:j<6) :
    Represents ((baseSeven arRef w)[j]!) ((baseSeven arReal x)[j]!) := by
  have e : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (divRep (subRep (add_rep (subRep (mul_rep (literal_rep (4) 1) (mul_rep (mul_rep (mul_rep (literal_rep 1 1) hw) hw) hw)) (mul_rep (mul_rep (literal_rep (27) 1) hw) hw)) (mul_rep (literal_rep (38) 1) hw)) (literal_rep (12) 1)) (literal_rep (12) 1))
  · exact (mul_rep (mul_rep (neg_rep (literal_rep (3) 4)) hw) (add_rep (subRep (mul_rep hw hw) (mul_rep (literal_rep (6) 1) hw)) (literal_rep (4) 1)))
  · exact (divRep (mul_rep hw (add_rep (subRep (mul_rep hw hw) (mul_rep (literal_rep (6) 1) hw)) (literal_rep (2) 1))) (literal_rep (3) 1))
  · exact (divRep (mul_rep (mul_rep (neg_rep hw) (subRep hw (literal_rep 1 1))) (add_rep (subRep (mul_rep hw hw) (mul_rep (literal_rep (6) 1) hw)) (literal_rep (6) 1))) (literal_rep (12) 1))
  · exact (divRep (mul_rep (mul_rep hw (subRep hw (literal_rep (4) 1))) (mul_rep (mul_rep (literal_rep 1 1) (subRep hw (literal_rep 1 1))) (subRep hw (literal_rep 1 1)))) (literal_rep (12) 1))
  · exact (literal_rep 1 1)

private theorem baseSevenNum (x : ℝ) (j : Nat) (hj:j<6) :
    (baseSeven arReal x)[j]! = low7 x j*(12:ℝ)⁻¹ := by
  have e : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [baseSeven,arReal,subR,divR,low7] <;> (try ring) <;> simp

private theorem mixNonzero : 1+v mixAddr≠0 := by
  have r : v 2383=1+v mixAddr := by
    have g : v 2383=v oneAddr+v mixAddr := add_sound (by decide +kernel)
    rw [show v oneAddr=1 from one_V] at g
    exact g
  rw [←r]
  exact nz_sound (by decide +kernel)

private theorem rawOneThird : v oneThirdAddr=(1:ℝ)/3 := by
  simpa only [Int.cast_one, Nat.cast_ofNat] using (literal_rep 1 3) oneThirdAddr (by decide +kernel)

private theorem scale_link : v scaleAddr * v wAddr = (1:ℝ)/3 := by
  have h := (divRep (immediate oneThirdAddr) (immediate wAddr)) scaleAddr scale_gate
  rw [h,rawOneThird]
  field_simp [ne_of_gt sourceW_bounds.1]

private theorem readOld7 (j : Nat) (hj:j<6) :
    v ((idsA[6]!)[j]!)=v scaleAddr*
      ((low7 (v wAddr) j*(12:ℝ)⁻¹+v mixAddr*(low6 (v wAddr) j*(12:ℝ)⁻¹))*
      (1+v mixAddr)⁻¹) := by
  have e := _root_.of_decide_eq_true (memberTrue old7Weights hj)
  have hU := baseSixEntryRep (some wAddr) (v wAddr) (immediate _) j hj
  have hV := baseSevenEntryRep (some wAddr) (v wAddr) (immediate _) j hj
  have ho : Represents (some oneAddr) (1:ℝ) := by
    rw [←show v oneAddr=1 from one_V]
    exact immediate _
  have hh := mul_rep (immediate scaleAddr)
    (divRep (add_rep hV (mul_rep (immediate mixAddr) hU)) (add_rep ho (immediate mixAddr)))
  have h := hh _ e
  rw [h,baseSixNum _ j hj,baseSevenNum _ j hj,div_eq_mul_inv]



noncomputable def W : ℝ := v wAddr
noncomputable def h : ℝ := v scaleAddr
noncomputable def denA : ℝ := valP W dA
noncomputable def mD : ℝ := W*(W-2)
noncomputable def mN : ℝ := -(W*W-6*W+4)

private theorem denA_expanded : denA=48*(W-1) := by
  norm_num [denA,dA,valP] <;> ring

theorem denA_NZ : denA≠0 := by
  rw [denA_expanded]
  have hw : W<1 := sourceW_bounds.2
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by linarith))

theorem mD_NZ : mD≠0 := by
  have hw0 : 0<W := sourceW_bounds.1
  have hw1 : W<1 := sourceW_bounds.2
  exact mul_ne_zero (ne_of_gt hw0) (sub_ne_zero.mpr (by linarith))

private theorem m_value : v mixAddr=mN/mD := by
  have wr := immediate wAddr
  have rep := divRep
    (neg_rep (add_rep (subRep (mul_rep wr wr) (mul_rep (literal_rep 6 1) wr))
      (literal_rep 4 1)))
    (mul_rep wr (subRep wr (literal_rep 2 1)))
  simpa [mN,mD,W,arReal] using rep _ mix_gate

theorem m_mul : mD*v mixAddr=mN := by
  rw [m_value]
  field_simp [mD_NZ]

private theorem relationA : denA=12*mD*(1+v mixAddr) := by
  calc
    _ = 12*(mD+mN) := by rw [denA_expanded];unfold mD mN;ring
    _ = _ := by rw [←m_mul];ring

private theorem openingRead (i j : Nat) (hi : i < 5) (hj : j < i) :
    v ((idsA[i]!)[j]!)=h*(((basicLow[i]!)[j]!).1:ℝ)/((basicLow[i]!)[j]!).2 := by
  have check := _root_.of_decide_eq_true
    (memberTrue (memberTrue allLowTaps (by omega : i < 7)) hj)
  have u := mul_rep (immediate scaleAddr)
    (literal_rep ((basicLow[i]!)[j]!).1 ((basicLow[i]!)[j]!).2)
  rw [lowPhysical,if_pos hi] at check
  have hv := u _ check
  simpa [h,mul_div_assoc] using hv

private theorem rowSix (j : Nat) (hj : j < 5) :
    v ((idsA[5]!)[j]!)=h*(low6 W j/12) := by
  have check := _root_.of_decide_eq_true
    (memberTrue (memberTrue allLowTaps (by decide : 5<7)) hj)
  have old := baseSixEntryRep (some wAddr) W (immediate _) j (by omega)
  have rep := mul_rep (immediate scaleAddr) old
  have hr : arRef.mul (some scaleAddr) (baseSix arRef (some wAddr))[j]! = some (idsA[5]!)[j]! := by
    simpa [lowPhysical] using check
  have out := rep _ hr
  rw [baseSixNum _ j (by omega),←div_eq_mul_inv] at out
  exact out

private theorem arithmeticOpening (i j : Nat) (hi : i < 5) (hj : j < i) :
    valP W (inTap i j)=denA*(((basicLow[i]!)[j]!).1:ℝ)/((basicLow[i]!)[j]!).2 := by
  have hex : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
  have jex : j=0∨j=1∨j=2∨j=3 := by omega
  rcases hex with rfl|rfl|rfl|rfl|rfl <;>
    rcases jex with rfl|rfl|rfl|rfl <;> (try omega) <;>
    norm_num [valP,inTap,Adata,basicLow,denA,dA] <;> ring

private theorem arithmeticSix (j : Nat) (hj : j < 5) :
    valP W (inTap 5 j)=denA*(low6 W j/12) := by
  have jex : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  rcases jex with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [valP,inTap,Adata,low6,denA,dA] <;> ring

private theorem arithmeticSeven (j : Nat) (hj : j < 6) :
    valP W (inTap 6 j)=mD*low7 W j+mN*low6 W j := by
  have jex : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases jex with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [valP,inTap,Adata,low6,low7,mD,mN] <;> ring

private theorem sevenNumerator (j : Nat) (hj : j < 6) :
    valP W (inTap 6 j)=
      denA*((low7 W j*(12:ℝ)⁻¹+v mixAddr*(low6 W j*(12:ℝ)⁻¹))*(1+v mixAddr)⁻¹) := by
  rw [arithmeticSeven j hj, relationA]
  have hm := m_mul
  have z := mixNonzero
  field_simp [z]
  rw [←hm]
  ring

private theorem clearA (x : ℝ) : h*x=(h/denA)*(denA*x) := by
  field_simp [denA_NZ]

/-- Exact real normalization of the full physical low numerator, on all
strict taps; the changed seventh row is read from the actual table. -/
theorem literalLowCoefficient (i j : Nat) (hi : i < 7) (hj : j < i) :
    coeffRead i j=(h/denA)*valP W (inTap i j) := by
  rw [coeffRead,af,if_pos hj]
  by_cases q : i < 5
  · rw [openingRead i j q hj,arithmeticOpening i j q hj]
    simp only [mul_div_assoc]
    exact clearA _
  by_cases e : i=5
  · subst i
    rw [rowSix j hj,arithmeticSix j hj]
    exact clearA _
  · have e6 : i=6 := by omega
    subst i
    rw [readOld7 j hj,sevenNumerator j hj]
    exact clearA _

private theorem rsum_eq_sumN (n : Nat) (f : Nat→ℝ) :
    ERK11HeadNumerators.rsum n f = ERK11PrefixRank.sumN n f := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [ERK11HeadNumerators.rsum,ERK11PrefixRank.sumN,ih]

private theorem euNumeric (t : Tree) (i : Nat) (hi : i < 7) :
    numeric t i = evaluatedProfile (fun i j=>(h/denA)*valP W (inTap i j)) t i := by
  induction t generalizing i with
  | leaf=>rfl
  | graft a b ha hb=>
    rw [numeric,evaluatedProfile,ha i hi,rsum_eq_sumN]
    have rhs :
        ERK11PrefixRank.sumN i (fun j=>coeffRead i j*numeric b j)=
        ERK11PrefixRank.sumN i (fun j=>h/denA*valP W (inTap i j)*
          evaluatedProfile (fun i j=>h/denA*valP W (inTap i j)) b j) := by
      have haux (n : Nat) (hn : n ≤ i) :
          ERK11PrefixRank.sumN n (fun j=>coeffRead i j*numeric b j)=
          ERK11PrefixRank.sumN n (fun j=>h/denA*valP W (inTap i j)*
            evaluatedProfile (fun i j=>h/denA*valP W (inTap i j)) b j) := by
        induction n with
        | zero=>rfl
        | succ n ih=>
          rw [ERK11PrefixRank.sumN,ERK11PrefixRank.sumN,ih (by omega),
            literalLowCoefficient i n hi (by omega),hb n (by omega)]
      exact haux i (Nat.le_refl i)
    rw [rhs]

theorem literalLowProfile (t : Tree) (i : Nat) (hi : i < 7) :
    ERKEndpoint.Reviewed.norm A (ERKEndpoint.Reviewed.toRK t) (pIndex i)=
      (h/denA)^(t.order-1)*valP W (profileNum t i) := by
  rw [←numeric_eq_norm t i (by omega),euNumeric t i hi,profile_scale,←val_profile]

#print axioms literalLowCoefficient
#print axioms literalLowProfile
end ERKPhysical.HeadBasis
