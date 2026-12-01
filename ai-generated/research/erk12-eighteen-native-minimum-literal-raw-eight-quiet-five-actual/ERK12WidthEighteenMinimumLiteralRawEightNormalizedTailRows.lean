module
public import ERK12WidthEighteenMinimumLiteralRawEightFiveTailMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def rawEightNormalizedTailEdge (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (i j : Fin 18) : K :=
  A i j*(b i*reflectedClock A i)/(b j*reflectedClock A j)

abbrev rawEightReadR : Fin 18 := literalRawEightFourthLast18
abbrev rawEightReadQ : Fin 18 := literalRawEightThirdLast18
abbrev rawEightReadP : Fin 18 := penultimate18

abbrev rawEightEdgeE (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  rawEightNormalizedTailEdge A b rawEightReadP rawEightReadQ
abbrev rawEightEdgeF (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  rawEightNormalizedTailEdge A b rawEightReadQ rawEightReadR
abbrev rawEightEdgeG (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  rawEightNormalizedTailEdge A b rawEightReadP rawEightReadR

theorem raw_eight_normalized_diag_row (w : Fin 18→K) (i : Fin 18) :
    rawEightNormalizedTailRow A b (diag (reflectedClock A) w) i=
      reflectedClock A i*rawEightNormalizedTailRow A b w i := by
  simp only [rawEightNormalizedTailRow,diag_apply,mul_div_assoc]

theorem raw_eight_quartic_compensation_cubic_end
    (strict : ∀ i j,i≤j → A i j=0) (yt : reflectedClock A (Fin.last 17)=0) :
    rawEightJ A b (Fin.last 17)=0 := by
  change (3:K)*mat A.transpose (fun i=>b i*(reflectedClock A i)^2) (Fin.last 17)-
    b (Fin.last 17)*(reflectedClock A (Fin.last 17))^3=0
  rw [mat_transpose_last strict,yt,zero_pow (by decide : (3:ℕ)≠0),mul_zero,mul_zero,sub_zero]

theorem raw_eight_literal_fourthlast_h
    (strict : ∀ i j,i≤j → A i j=0) (yt : reflectedClock A (Fin.last 17)=0) :
    quadraticSeed A b rawEightReadR=
      2*(A rawEightReadQ rawEightReadR*(reflectedClock A rawEightReadQ*b rawEightReadQ)+
        A rawEightReadP rawEightReadR*(reflectedClock A rawEightReadP*b rawEightReadP))-
      b rawEightReadR*(reflectedClock A rawEightReadR)^2 := by
  let r := rawEightReadR
  let q := rawEightReadQ
  let p := rawEightReadP
  let y := reflectedClock A
  have endB : diag y b (Fin.last 17)=0 := by
    change y (Fin.last 17)*b (Fin.last 17)=0
    rw [show y (Fin.last 17)=0 from yt,zero_mul]
  rw [quadratic_seed_literal]
  change (2:K)*mat A.transpose (diag y b) r-diag y (diag y b) r=_
  rw [mat_transpose_literal_raw_eight_fourthlast strict,endB,mul_zero,add_zero]
  change (2:K)*(A q r*(y q*b q)+A p r*(y p*b p))-y r*(y r*b r)=_
  ring

/-- Normalized tail input of h, A-transpose h and the cubic seed.
All denominators are the actual nonzero pointwise b_i*y_i. -/
structure RawEightNormalizedLastThreeReads (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) : Prop where
  hR : rawEightNormalizedTailRow A b (quadraticSeed A b) rawEightReadR=
    2*(rawEightEdgeF A b+rawEightEdgeG A b)-reflectedClock A rawEightReadR
  hQ : rawEightNormalizedTailRow A b (quadraticSeed A b) rawEightReadQ=
    2*rawEightEdgeE A b-reflectedClock A rawEightReadQ
  hP : rawEightNormalizedTailRow A b (quadraticSeed A b) rawEightReadP= -reflectedClock A rawEightReadP
  gR : rawEightNormalizedTailRow A b (rawEightG A b) rawEightReadR=
    rawEightEdgeF A b*rawEightNormalizedTailRow A b (quadraticSeed A b) rawEightReadQ+
      rawEightEdgeG A b*rawEightNormalizedTailRow A b (quadraticSeed A b) rawEightReadP
  gQ : rawEightNormalizedTailRow A b (rawEightG A b) rawEightReadQ=
    rawEightEdgeE A b*rawEightNormalizedTailRow A b (quadraticSeed A b) rawEightReadP
  gP : rawEightNormalizedTailRow A b (rawEightG A b) rawEightReadP=0
  jR : rawEightNormalizedTailRow A b (rawEightJ A b) rawEightReadR=
    3*(reflectedClock A rawEightReadQ*rawEightEdgeF A b+
      reflectedClock A rawEightReadP*rawEightEdgeG A b)-(reflectedClock A rawEightReadR)^2
  jQ : rawEightNormalizedTailRow A b (rawEightJ A b) rawEightReadQ=
    3*reflectedClock A rawEightReadP*rawEightEdgeE A b-(reflectedClock A rawEightReadQ)^2
  jP : rawEightNormalizedTailRow A b (rawEightJ A b) rawEightReadP= -(reflectedClock A rawEightReadP)^2

theorem original_raw_eight_normalized_last_three_reads
    (strict : ∀ i j,i≤j → A i j=0)
    (yt : reflectedClock A (Fin.last 17)=0) (ht : quadraticSeed A b (Fin.last 17)=0)
    (r0 : b rawEightReadR*reflectedClock A rawEightReadR≠0)
    (q0 : b rawEightReadQ*reflectedClock A rawEightReadQ≠0)
    (p0 : b rawEightReadP*reflectedClock A rawEightReadP≠0) :
    RawEightNormalizedLastThreeReads A b := by
  have rows := original_raw_eight_four_tail_reads strict yt ht
  obtain ⟨br,yr⟩ := mul_ne_zero_iff.mp r0
  obtain ⟨bq,yq⟩ := mul_ne_zero_iff.mp q0
  obtain ⟨bp,yp⟩ := mul_ne_zero_iff.mp p0
  constructor
  · simp only [rawEightNormalizedTailRow,rawEightEdgeF,rawEightEdgeG,rawEightNormalizedTailEdge]
    rw [raw_eight_literal_fourthlast_h strict yt]
    field_simp [br,yr] <;> ring
  · simp only [rawEightNormalizedTailRow,rawEightEdgeE,rawEightNormalizedTailEdge]
    rw [rows.thirdH]
    field_simp [bq,yq] <;> ring
  · unfold rawEightNormalizedTailRow
    rw [rows.penH]
    field_simp [bp,yp] <;> ring
  · simp only [rawEightNormalizedTailRow,rawEightEdgeF,rawEightEdgeG,rawEightNormalizedTailEdge]
    rw [rows.fourthG,original_raw_eight_paid_ratio_factor _ _ _ _ q0,
      original_raw_eight_paid_ratio_factor _ _ _ _ p0]
    rw [add_div]
  · simp only [rawEightNormalizedTailRow,rawEightEdgeE,rawEightNormalizedTailEdge]
    rw [rows.thirdG,original_raw_eight_paid_ratio_factor _ _ _ _ p0]
  · unfold rawEightNormalizedTailRow
    rw [rows.penG,zero_div]
  · simp only [rawEightNormalizedTailRow,rawEightEdgeF,rawEightEdgeG,rawEightNormalizedTailEdge]
    rw [rows.fourthJ]
    field_simp [br,yr] <;> ring
  · simp only [rawEightNormalizedTailRow,rawEightEdgeE,rawEightNormalizedTailEdge]
    rw [rows.thirdJ]
    field_simp [bq,yq] <;> ring
  · unfold rawEightNormalizedTailRow
    rw [rows.penJ]
    field_simp [bp,yp] <;> ring

#print axioms raw_eight_quartic_compensation_cubic_end
#print axioms raw_eight_literal_fourthlast_h
#print axioms original_raw_eight_normalized_last_three_reads

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
