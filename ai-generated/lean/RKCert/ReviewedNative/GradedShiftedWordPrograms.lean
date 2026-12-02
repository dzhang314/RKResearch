module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
public import RKCert.ReviewedNative.GradedPathHeightMarkedWords

@[expose] public section

/-! Convert physical shifted-matrix and shifted-clock words into the
normalized-tree model, with their exact paid grade. -/
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch
open RKResearch.Certified.GradedPathHeight.Words
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def edgeMatrix (A : Matrix I I K) (g : K) := A-g • (1:Matrix I I K)

theorem act_hop (A : Matrix I I K) (g : K) (x : I→K) :
    act A (.hop g) x=fw (edgeMatrix A g) 1 x := by
  change A *ᵥ x - g • x = _
  simp only [fw,pow_one,edgeMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

omit [DecidableEq I] in
theorem act_mark (A : Matrix I I K) (z : K) (x : I→K) :
    act A (.mark z) x=GradedPathHeight.Words.diag (nodes A) z x := by
  funext i
  change nodes A i * x i-z*x i=(nodes A i-z)*x i
  rw [sub_mul]

theorem read_hops (A : Matrix I I K) (b : I→K) (g : K) (n : ℕ) (w : List (Letter K))
    (x : I→K) : reading A b (List.replicate n (.hop g) ++ w) x=
      reading A b w (fw (edgeMatrix A g) n x) := by
  induction n generalizing x with
  | zero => simp only [List.replicate_zero,List.nil_append,fw,pow_zero,Matrix.one_mulVec]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change reading A b (List.replicate n (.hop g) ++ w) (act A (.hop g) x)=_
    rw [ih,act_hop,fw_fw]

theorem read_hops_only (A : Matrix I I K) (b : I→K) (g : K) (n : ℕ) (x : I→K) :
    reading A b (List.replicate n (.hop g)) x=b ⬝ᵥ fw (edgeMatrix A g) n x := by
  simpa only [List.append_nil,reading,row_apply] using read_hops A b g n [] x

def oneProg (g : K) (r : ℕ) (z : K) : List (Letter K) :=
  List.replicate r (.hop g) ++ .mark z :: List.replicate (6-r) (.hop g)
def twoProg (g : K) (r t : ℕ) (z y : K) : List (Letter K) :=
  List.replicate r (.hop g) ++ .mark z :: (List.replicate (t-r-1) (.hop g) ++
    .mark y :: List.replicate (6-t) (.hop g))

theorem read_oneProg (A : Matrix I I K) (b : I→K) (g : K) (r : ℕ) (z : K) :
    reading A b (oneProg g r z) 1=oneRead (edgeMatrix A g) (nodes A) b r z := by
  rw [oneProg,read_hops]
  change reading A b (List.replicate (6-r) (.hop g)) (act A (.mark z) _)=_
  simp only [read_hops_only,act_mark,oneRead]

theorem read_twoProg (A : Matrix I I K) (b : I→K) (g : K) (r t : ℕ) (z y : K) :
    reading A b (twoProg g r t z y) 1=twoRead (edgeMatrix A g) (nodes A) b r t z y := by
  rw [twoProg,read_hops]
  change reading A b (List.replicate (t-r-1) (.hop g) ++ .mark y :: _) (act A (.mark z) _)=_
  rw [read_hops,act_mark]
  change reading A b (List.replicate (6-t) (.hop g)) (act A (.mark y) _)=_
  simp only [read_hops_only,act_mark,twoRead,early]

variable [CharZero K] {A : Matrix I I K} {b : I→K}

theorem true_tall (h : HasOrder 8 A b) (g : K) {n : ℕ} (hn : n≤7) :
    b ⬝ᵥ fw (edgeMatrix A g) n 1=model (List.replicate n (.hop g)) 1 := by
  rw [← read_hops_only,reading_one h]
  simp only [List.length_replicate]
  omega

theorem true_single (h : HasOrder 8 A b) (g : K) {r : ℕ} (hr : r≤6) (z : K) :
    oneRead (edgeMatrix A g) (nodes A) b r z=model (oneProg g r z) 1 := by
  rw [← read_oneProg,reading_one h]
  simp only [oneProg,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem true_double (h : HasOrder 8 A b) (g : K) {r t : ℕ} (lt : r<t) (up : t≤6) (z y : K) :
    twoRead (edgeMatrix A g) (nodes A) b r t z y=model (twoProg g r t z y) 1 := by
  rw [← read_twoProg,reading_one h]
  simp only [twoProg,List.length_append,List.length_cons,List.length_replicate]
  omega

end RKResearch.Certified.Graded.ShiftedWords
