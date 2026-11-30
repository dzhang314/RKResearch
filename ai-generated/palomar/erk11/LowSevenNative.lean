module

public import DecoderSemantics
public import LowTailCode
public import ClockLowTail

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards ERK11ClockDecoder Finset
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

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

private theorem sum7_fixed (f : Nat→ℝ) : ∑ j∈range 7,f j=sum7 f := by
  rw [sum_range_succ f 6,sum_range_succ f 5,sum_range_succ f 4,sum_range_succ f 3,
      sum_range_succ f 2,sum_range_succ f 1,sum_range_succ f 0,sum_range_zero]
  simp [sum7]

theorem literalInitialClock : (A *ᵥ 1) 0=0 := by
  rw [actual_clock]
  change v (idsC[0]!)=0
  rw [show idsC[0]! = zeroId by decide +kernel,zero_V]

/-- Physical stage seven (zero-based 6) is precisely z=1/3, despite
the literal lower triangular affine donor mixture. -/
theorem literalSeventhClock : (A *ᵥ 1) 6=(1:ℝ)/3 := by
  let f (j : Nat) := v (af 6 j)
  let g (j : Nat) := v scaleAddr*
      ((low7 (v wAddr) j*(12:ℝ)⁻¹+v mixAddr*(low6 (v wAddr) j*(12:ℝ)⁻¹))*
      (1+v mixAddr)⁻¹)
  have hcut : (∑ j∈range 17,f j)=∑ j∈range 7,f j := by
    symm
    apply Finset.sum_subset (range_mono (by decide))
    intro j _ hj
    have h0 : ¬j<7 := by simpa using hj
    have h1 : ¬j<6 := by omega
    simp [f,af,h1,zero_V]
  have hsum : (∑ j∈range 7,f j)=sum7 g := by
    rw [←sum7_fixed]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases q : j<6
    · unfold f g
      rw [af,if_pos q]
      exact readOld7 j q
    · have e:j=6 := by have := mem_range.mp hj; omega
      subst j
      simp [f,g,af,zero_V,low6,low7]
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [A,Pi.one_apply,mul_one]
  change (∑ j : Fin 17,f j.val)=(1:ℝ)/3
  rw [Fin.sum_univ_eq_sum_range f 17,hcut,hsum]
  change sum7 (fun j=>v scaleAddr*
      ((low7 (v wAddr) j*(12:ℝ)⁻¹+v mixAddr*(low6 (v wAddr) j*(12:ℝ)⁻¹))*
      (1+v mixAddr)⁻¹))=_
  rw [low7_mixed_clock (v wAddr) (v mixAddr) (v scaleAddr) ((12:ℝ)⁻¹)
      ((1+v mixAddr)⁻¹) (by norm_num) (mul_inv_cancel₀ mixNonzero),scale_link]

#print axioms literalInitialClock
#print axioms literalSeventhClock
end ERKPhysical.ClockMesh

