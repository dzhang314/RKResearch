module

public import RKCert.ReviewedNative.Chronological.GradedPathWord

@[expose] public section

namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial Matrix
open scoped Polynomial
noncomputable section

/-- The finite expansion of coefficient m (after shifting the input
valuation to zero). A term records the input degree and the nonempty
chronological path of matrix coefficients. -/
def coefficientTerms (m : ℕ) : List (ℕ × List GradedLetter) :=
  (List.finRange m).flatMap fun g =>
    (List.finRange (g.val+1)).flatMap fun e =>
      let a : GradedLetter := ⟨g.val+1,e.val,e.isLt⟩
      (m-(g.val+1), [a]) ::
        (coefficientTerms (m-(g.val+1))).map (fun t => (t.1,t.2++[a]))
termination_by m
decreasing_by have := g.isLt; omega

theorem coefficientTerms_zero : coefficientTerms 0 = [] := by
  rw [coefficientTerms]; rfl

theorem pathGrade_append (l r : List GradedLetter) :
    pathGrade (l++r)=pathGrade l+pathGrade r := by
  simp [pathGrade,List.sum_append]

/-- Every term in the expansion has total grade exactly m. -/
theorem coefficientTerms_grade (m : ℕ) (t : ℕ × List GradedLetter)
    (ht : t ∈ coefficientTerms m) :
    t.2≠[] ∧ t.1+pathGrade t.2=m := by
  induction m using Nat.strong_induction_on generalizing t
  rename_i m ih
  ·
    rw [coefficientTerms] at ht
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp ht
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons] at he
    rcases he with h|h
    · subst t
      simp only [ne_eq,List.cons_ne_nil,not_false_eq_true,true_and,pathGrade,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      have := g.isLt
      omega
    · obtain ⟨u,hu, rfl⟩ := List.mem_map.mp h
      have := g.isLt
      obtain ⟨hn,hg⟩ := ih (m-(g.val+1)) (by omega) u hu
      constructor
      · simp
      · change u.1+pathGrade (u.2++[⟨g.val+1,e.val,e.isLt⟩])=m
        rw [pathGrade_append]
        simp only [pathGrade,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hg ⊢
        omega

theorem pathWord_append_single (l : List GradedLetter) (hl : l≠[])
    (a : GradedLetter) :
    pathWord (l++[a]) = pathWord l ++ false :: List.replicate a.exponent true := by
  induction l with
  | nil => contradiction
  | cons b tail ih =>
    cases tail with
    | nil => rfl
    | cons c tail =>
      simp only [List.cons_append,pathWord]
      have he := ih (by simp)
      simp only [List.cons_append] at he
      rw [he]
      simp [List.append_assoc]

variable {K η F : Type*} [Field K] [Fintype η] [DecidableEq η] [AddCommMonoid F] [Module K F]

/-- Product of coefficient matrices in the actual order of application. -/
def pathMatrix (M : GradedLetter → Matrix η η K) : List GradedLetter → Matrix η η K
  | [] => 1
  | a::l => pathMatrix M l * M a

theorem pathMatrix_append (M : GradedLetter → Matrix η η K) (l r : List GradedLetter) :
    pathMatrix M (l++r)=pathMatrix M r*pathMatrix M l := by
  induction l with
  | nil => simp [pathMatrix]
  | cons a l ih => simp [pathMatrix,ih,mul_assoc]

/-- Scalar word as a linear operator. -/
def linearWord (B X : F→ₗ[K] F) : List Bool → F→ₗ[K] F
  | [] => LinearMap.id
  | b::l => (linearWord B X l).comp (if b then X else B)

theorem linearWord_apply (B X : F→ₗ[K] F) (l : List Bool) (v : F) :
    linearWord B X l v = modelWord B X l v := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [linearWord,modelWord,ih]

theorem linearWord_append (B X : F→ₗ[K] F) (l r : List Bool) :
    linearWord B X (l++r)=(linearWord B X r).comp (linearWord B X l) := by
  ext v
  simp [linearWord_apply,modelWord_append']

/-- The componentwise scalar operation, followed by the matrix action. -/
def termValue (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f : ℕ→η→F) (t : ℕ × List GradedLetter) : η→F :=
  mix (pathMatrix M t.2) (fun j => linearWord B X (pathWord t.2) (f t.1 j))

def coeffStep (X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (a : GradedLetter) (u : η→F) : η→F :=
  mix (M a) (fun j => linearWord X X (List.replicate a.exponent true) (u j))

omit [DecidableEq η] in
theorem coeffStep_add (X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (a : GradedLetter) (u v : η→F) :
    coeffStep X M a (u+v)=coeffStep X M a u+coeffStep X M a v := by
  funext i
  simp [coeffStep,mix,smul_add,Finset.sum_add_distrib]

omit [DecidableEq η] in
theorem coeffStep_zero (X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (a : GradedLetter) :
    coeffStep X M a 0=0 := by
  funext i
  simp [coeffStep,mix]

theorem linearWord_clock_independent (B X : F→ₗ[K] F) (e : ℕ) :
    linearWord B X (List.replicate e true)=linearWord X X (List.replicate e true) := by
  ext v
  simp [linearWord_apply,modelWord_clock_power]

theorem termValue_single (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f : ℕ→η→F) (k : ℕ) (a : GradedLetter) :
    termValue B X M f (k,[a])=coeffStep X M a (f k) := by
  simp [termValue,pathMatrix,pathWord,coeffStep,linearWord_clock_independent B X]

theorem termValue_append (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f : ℕ→η→F) (t : ℕ×List GradedLetter) (ht : t.2≠[])
    (a : GradedLetter) :
    termValue B X M f (t.1,t.2++[a]) =
      coeffStep X M a (fun j => B (termValue B X M f t j)) := by
  unfold termValue coeffStep
  simp only [pathMatrix_append,pathMatrix,one_mul,pathWord_append_single _ ht,
    linearWord_append,linearWord, Bool.false_eq_true,ite_false,
    LinearMap.comp_apply,linearWord_clock_independent B X]
  rw [← mix_mul]
  congr 1
  have hB := mix_commutes B (pathMatrix M t.2)
    (fun j => linearWord B X (pathWord t.2) (f t.1 j))
  have hX := mix_commutes (linearWord X X (List.replicate a.exponent true))
    (pathMatrix M t.2)
    (fun j => B (linearWord B X (pathWord t.2) (f t.1 j)))
  funext j
  rw [congrFun hB j]
  exact (congrFun hX j).symm

/-- The finite coefficient expansion, without any series convergence. -/
def expansionCoefficient (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f : ℕ→η→F) (m : ℕ) : η→F :=
  ((coefficientTerms m).map (termValue B X M f)).sum

omit [DecidableEq η] in
theorem coeffStep_list_sum (X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (a : GradedLetter) (l : List (η→F)) :
    coeffStep X M a l.sum=(l.map (coeffStep X M a)).sum := by
  induction l with
  | nil => simp [coeffStep_zero]
  | cons u l ih => simp [coeffStep_add,ih]

omit [Fintype η] [DecidableEq η] in
theorem map_linear_list_sum (B : F→ₗ[K] F) (l : List (η→F)) :
    (fun j => B (l.sum j))=(l.map (fun v j => B (v j))).sum := by
  induction l with
  | nil => ext i; simp
  | cons u l ih =>
    ext i
    simp [congrFun ih i]


theorem sum_map_flatMap' {α β V : Type*} [AddCommMonoid V]
    (l : List α) (g : α→List β) (f : β→V) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

/-- The exact graded recursion, equal to the finite path expansion. In
coefficient m, multiplication by a positive-grade M reads only earlier
coefficients. -/
theorem expansionCoefficient_rec (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f : ℕ→η→F) (m : ℕ) :
    expansionCoefficient B X M f m =
      ((List.finRange m).map fun g =>
        ((List.finRange (g.val+1)).map fun e =>
          coeffStep X M ⟨g.val+1,e.val,e.isLt⟩
            (f (m-(g.val+1)) + fun j => B (expansionCoefficient B X M f (m-(g.val+1)) j))).sum).sum := by
  unfold expansionCoefficient
  conv_lhs => rw [coefficientTerms,sum_map_flatMap']
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  rw [sum_map_flatMap']
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [List.map_cons,List.sum_cons,termValue_single]
  rw [coeffStep_add]
  congr 1
  rw [map_linear_list_sum,coeffStep_list_sum]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact termValue_append B X M f t (coefficientTerms_grade _ t ht).1 ⟨g.val+1,e.val,e.isLt⟩

/-- Uniqueness of the triangular coefficient recurrence through any
cutoff, so the expansion is the coefficient of the actual formal
linear solve, not just a pathwise identity. -/
theorem expansionCoefficient_unique (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f u : ℕ→η→F) (w : ℕ)
    (rec : ∀ m≤w, u m =
      ((List.finRange m).map fun g =>
        ((List.finRange (g.val+1)).map fun e =>
          coeffStep X M ⟨g.val+1,e.val,e.isLt⟩
            (f (m-(g.val+1)) + fun j => B (u (m-(g.val+1)) j))).sum).sum) :
    ∀ m≤w, u m=expansionCoefficient B X M f m := by
  intro m
  induction m using Nat.strong_induction_on
  rename_i m ih
  intro hm
  rw [rec m hm,expansionCoefficient_rec]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have := g.isLt
  rw [ih (m-(g.val+1)) (by omega) (by omega)]

section Transfer
variable {H : Type*} [AddCommMonoid H] [Module K H]

omit [DecidableEq η] in
theorem decode_mix (D : H→ₗ[K] F) (M : Matrix η η K) (u : η→H) (i : η) :
    D (mix M u i)=mix M (fun j => D (u j)) i := by
  simp [mix,map_sum,map_smul]

omit [Fintype η] [DecidableEq η] in
theorem decode_list_sum (D : H→ₗ[K] F) (l : List (η→H)) (i : η) :
    D (l.sum i)=(l.map (fun v => D (v i))).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih]

/-- General scalar circuit applies to each term of the graded recurrence. -/
theorem expansionCoefficient_transfer
    (B X : F→ₗ[K] F) (B' X' : H→ₗ[K] H)
    (E : F→ₗ[K] H) (D : H→ₗ[K] F)
    (M : GradedLetter→Matrix η η K) (f : ℕ→η→F) (w : ℕ)
    (circuit : ∀ k≤w, ∀ j : η, ∀ bs : List Bool, bs.length<w →
      D (linearWord B' X' bs (E (f k j))) = linearWord B X bs (f k j))
    (m : ℕ) (hm : m≤w) (i : η) :
    D (expansionCoefficient B' X' M (fun k j => E (f k j)) m i) =
      expansionCoefficient B X M f m i := by
  unfold expansionCoefficient
  rw [decode_list_sum]
  have hr := decode_list_sum (LinearMap.id : F→ₗ[K] F) ((coefficientTerms m).map (termValue B X M f)) i
  simp only [LinearMap.id_apply] at hr
  rw [hr]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  obtain ⟨hn,hg⟩ := coefficientTerms_grade m t ht
  have hw : (pathWord t.2).length<w := (pathWord_length _ hn).trans_le (by omega)
  simp only [Function.comp_apply, termValue]
  rw [decode_mix]
  congr 1
  funext j
  exact circuit t.1 (by omega) j _ hw

end Transfer

/-- The coefficient equations of u=M(f+Bu); all coefficients are
numbered relative to the known input valuation. -/
def SolvesRecurrence (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f u : ℕ→η→F) (w : ℕ) : Prop :=
  ∀ m≤w, u m =
      ((List.finRange m).map fun g =>
        ((List.finRange (g.val+1)).map fun e =>
          coeffStep X M ⟨g.val+1,e.val,e.isLt⟩
            (f (m-(g.val+1)) + fun j => B (u (m-(g.val+1)) j))).sum).sum

theorem expansion_solves (B X : F→ₗ[K] F) (M : GradedLetter→Matrix η η K)
    (f : ℕ→η→F) (w : ℕ) : SolvesRecurrence B X M f (expansionCoefficient B X M f) w :=
  fun m _ => expansionCoefficient_rec B X M f m

theorem linearWord_matrix {ι : Type*} [Fintype ι] (X B : Matrix ι ι K)
    (l : List Bool) (v : ι→K) :
    linearWord B.mulVecLin X.mulVecLin l v=matrixWord X B l v := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [linearWord,matrixWord,ih]

theorem linearWord_site_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (clock : ι→K) (e : ℕ) (v : ι→K) (i : ι) :
    linearWord (diagonal clock).mulVecLin (diagonal clock).mulVecLin
      (List.replicate e true) v i=clock i^e*v i := by
  induction e generalizing v with
  | zero => simp [linearWord]
  | succ e ih =>
    simp only [List.replicate_succ,linearWord,ite_true,LinearMap.comp_apply,
      Matrix.mulVecLin_apply,ih,Matrix.mulVec_diagonal,pow_succ]
    ring

theorem linearWord_time_power (e : ℕ) (v : K[X]) :
    linearWord (LinearMap.mulLeft K Polynomial.X) (LinearMap.mulLeft K Polynomial.X)
      (List.replicate e true) v=Polynomial.X^e*v := by
  induction e generalizing v with
  | zero => simp [linearWord]
  | succ e ih =>
    simp only [List.replicate_succ,linearWord,ite_true,LinearMap.comp_apply,
      LinearMap.mulLeft_apply,ih,pow_succ]
    ring

omit [DecidableEq η] in
/-- A physical coefficient operation is exactly multiplication by the
matrix coefficient times the corresponding scalar clock power. -/
theorem coeffStep_site {ι : Type*} [Fintype ι] [DecidableEq ι]
    (clock : ι→K) (M : GradedLetter→Matrix η η K) (a : GradedLetter)
    (u : η→ι→K) (i : η) (s : ι) :
    coeffStep (diagonal clock).mulVecLin M a u i s=
      ∑ j, M a i j * clock s^a.exponent * u j s := by
  simp only [coeffStep,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearWord_site_power,mul_assoc]

omit [DecidableEq η] in
/-- A model coefficient operation is multiplication by the matrix
coefficient times the corresponding scalar time monomial. -/
theorem coeffStep_time (M : GradedLetter→Matrix η η K) (a : GradedLetter)
    (u : η→K[X]) (i : η) :
    coeffStep (LinearMap.mulLeft K Polynomial.X) M a u i=
      ∑ j, M a i j • (Polynomial.X^a.exponent*u j) := by
  simp only [coeffStep,mix,linearWord_time_power]


set_option maxHeartbeats 2000000 in
/-- The full finite graded linear solve through any relative degree
w. The circuit needs only scalar words of length strictly less than w.
Unlike the termwise theorem, this directly compares solutions of the
triangular coefficient recurrence. -/
theorem graded_linear_solve {ι : Type*} [Fintype ι]
    (X B : Matrix ι ι K)
    (E : K[X] →ₗ[K] (ι→K)) (D : (ι→K)→ₗ[K] K[X])
    (N w : ℕ)
    (circuit : ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
      D (matrixWord X B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G)
    (M : GradedLetter→Matrix η η K) (f v : ℕ→η→K[X])
    (u : ℕ→η→ι→K) (hf : ∀ k≤w, ∀ j, (f k j).natDegree<N)
    (hv : SolvesRecurrence primitive (LinearMap.mulLeft K Polynomial.X) M f v w)
    (hu : SolvesRecurrence B.mulVecLin X.mulVecLin M (fun k j=>E (f k j)) u w)
    (m : ℕ) (hm : m≤w) (i : η) :
    D (u m i)=v m i := by
  have heU := expansionCoefficient_unique B.mulVecLin X.mulVecLin M (fun k j=>E (f k j)) u w hu m hm
  have heV := expansionCoefficient_unique primitive (LinearMap.mulLeft K Polynomial.X) M f v w hv m hm
  rw [heU,heV]
  refine expansionCoefficient_transfer primitive (LinearMap.mulLeft K Polynomial.X)
    B.mulVecLin X.mulVecLin E D M f w ?_ m hm i
  intro k hk j bs hbs
  rw [linearWord_matrix,linearWord_apply]
  exact circuit (f k j) (hf k hk j) bs hbs


end
end RKResearch.Certified.Graded.SquareCircuit
