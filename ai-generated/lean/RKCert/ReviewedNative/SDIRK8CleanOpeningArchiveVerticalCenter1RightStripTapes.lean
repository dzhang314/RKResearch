module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ComplementData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1WeightedStripRead
public import RKCert.ReviewedNative.IntegerChunkedBezout

@[expose] public section

/-! The right sides of the original integral factor checks,
represented as seven short shifted terms per projection. Only
the two tail shapes are finite checks in this module. No packed
value, comparison to the tensor, or factor equality is checked. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open VerticalCenter2Cross (mulReal mulImag)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneRhsRealTerms : List (ℤ×ZP) :=
  shiftedTerms 1 actualH1.1 0 centerOneCubicQ.1++
    shiftedTerms 2 actualH1.2 0 centerOneCubicQ.2

def centerOneRhsImagTerms : List (ℤ×ZP) :=
  shiftedTerms 1 actualH1.2 0 centerOneCubicQ.1++
    shiftedTerms 1 actualH1.1 0 centerOneCubicQ.2

private theorem center_one_rhs_real_terms_read (x : ℤ) :
    weightedRead x centerOneRhsRealTerms=Packing.read x (mulReal centerOneCubicQ actualH1) := by
  simp only [centerOneRhsRealTerms,weighted_read_append,weighted_read_shifted_terms,
    pow_zero,mul_one,one_mul,mul_assoc,mulReal,Packing.read,Int.cast_id]

private theorem center_one_rhs_imag_terms_read (x : ℤ) :
    weightedRead x centerOneRhsImagTerms=Packing.read x (mulImag centerOneCubicQ actualH1) := by
  simp only [centerOneRhsImagTerms,weighted_read_append,weighted_read_shifted_terms,
    pow_zero,mul_one,one_mul,mulImag,Packing.read]

private theorem term_length_of_check {a : List (ℤ×ZP)}
    (h : a.all (fun t=>decide (t.2.length≤8*6))=true) :
    ∀ t∈a,t.2.length≤8*6 := by
  intro t ht
  exact of_decide_eq_true ((List.all_eq_true.mp h) t ht)

private theorem real_term_lengths : ∀ t∈centerOneRhsRealTerms,t.2.length≤8*6 :=
  term_length_of_check (by decide)

private theorem imag_term_lengths : ∀ t∈centerOneRhsImagTerms,t.2.length≤8*6 :=
  term_length_of_check (by decide)

def centerOneRhsRealTape (x : ℤ) : ZP := weightedStripValues x 8 6 centerOneRhsRealTerms
def centerOneRhsImagTape (x : ℤ) : ZP := weightedStripValues x 8 6 centerOneRhsImagTerms

theorem center_one_rhs_real_tape_read (x : ℤ) :
    eval (centerOneRhsRealTape x) (x^8)=Packing.read x (mulReal centerOneCubicQ actualH1) :=
  (weighted_strip_values_eval x 8 6 centerOneRhsRealTerms real_term_lengths).trans
    (center_one_rhs_real_terms_read x)

theorem center_one_rhs_imag_tape_read (x : ℤ) :
    eval (centerOneRhsImagTape x) (x^8)=Packing.read x (mulImag centerOneCubicQ actualH1) :=
  (weighted_strip_values_eval x 8 6 centerOneRhsImagTerms imag_term_lengths).trans
    (center_one_rhs_imag_terms_read x)

def centerOneRhsRealBound : ℕ :=
  Packing.norm centerOneCubicQ.1*Chunked.weight centerOneH1RealBlocks+
    2*(Packing.norm centerOneCubicQ.2*Chunked.weight centerOneH1ImagBlocks)

def centerOneRhsImagBound : ℕ :=
  Packing.norm centerOneCubicQ.1*Chunked.weight centerOneH1ImagBlocks+
    Packing.norm centerOneCubicQ.2*Chunked.weight centerOneH1RealBlocks

theorem center_one_rhs_real_bound_read :
    Packing.bound (mulReal centerOneCubicQ actualH1)=centerOneRhsRealBound := by
  have two : (2:ℤ).natAbs=2 := rfl
  simp only [mulReal,Packing.bound,actualH1,Chunked.weights,centerOneRhsRealBound,two]

theorem center_one_rhs_imag_bound_read :
    Packing.bound (mulImag centerOneCubicQ actualH1)=centerOneRhsImagBound := by
  simp only [mulImag,Packing.bound,actualH1,Chunked.weights,centerOneRhsImagBound]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
