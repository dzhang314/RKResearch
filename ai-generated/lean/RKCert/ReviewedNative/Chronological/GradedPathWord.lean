module
public import RKCert.ReviewedNative.Chronological.SquareCircuitPhysical
@[expose] public section
namespace RKResearch.Certified.Graded.SquareCircuit
open Polynomial Matrix
open scoped Polynomial

/-- A graded matrix coefficient is labelled by its positive h-grade and
its time exponent, strictly smaller than the grade. -/
structure GradedLetter where
  grade : ℕ
  exponent : ℕ
  grade_bound : exponent < grade

/-- Positive-grade coefficient paths, in chronological order. -/
def pathGrade (l : List GradedLetter) : ℕ := (l.map GradedLetter.grade).sum

/-- The scalar word for one term in the Neumann expansion. Each
coefficient contributes a clock power, and adjacent coefficients are
separated by a primitive. The empty path makes no contribution. -/
def pathWord : List GradedLetter → List Bool
  | [] => []
  | [a] => List.replicate a.exponent true
  | a :: b :: tail => List.replicate a.exponent true ++ false :: pathWord (b::tail)

theorem pathWord_length (l : List GradedLetter) (h : l ≠ []) :
    (pathWord l).length < pathGrade l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil =>
      simpa [pathWord,pathGrade] using a.grade_bound
    | cons b tail =>
      have hi := ih (by simp)
      simp only [pathWord,List.length_append,List.length_replicate,List.length_cons]
      change (pathWord (b::tail)).length < _ at hi
      change a.exponent+((pathWord (b::tail)).length+1) < a.grade+pathGrade (b::tail)
      have ha := a.grade_bound
      omega

/-- A path in the linear recursion, written without interspersing clock
and primitive symbols. Each coefficient acts after the preceding
coefficient and primitive. -/
def alternatingPath {F : Type*} (B X : F→F) : List GradedLetter → F → F
  | [],v => v
  | [a],v => X^[a.exponent] v
  | a::b::tail,v => alternatingPath B X (b::tail) (B (X^[a.exponent] v))

theorem modelWord_append' {F : Type*} (B X : F→F) (a b : List Bool) (v : F) :
    modelWord B X (a++b) v = modelWord B X b (modelWord B X a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons c a ih =>
    simp only [List.cons_append,modelWord]
    exact ih _

theorem modelWord_clock_power {F : Type*} (B X : F→F) (e : ℕ) (v : F) :
    modelWord B X (List.replicate e true) v = X^[e] v := by
  induction e generalizing v with
  | zero => rfl
  | succ e ih =>
    rw [List.replicate_succ,modelWord,if_pos rfl,ih,Function.iterate_succ_apply]

theorem pathWord_alternating {F : Type*} (B X : F→F) (l : List GradedLetter) (v : F) :
    modelWord B X (pathWord l) v = alternatingPath B X l v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => exact modelWord_clock_power B X a.exponent v
    | cons b tail =>
      simp only [pathWord,alternatingPath,modelWord_append',modelWord_clock_power,
        modelWord,Bool.false_eq_true,if_false]
      exact ih _

variable {K ι : Type*} [Field K] [Fintype ι]
noncomputable section
section Tensor
variable {η F : Type*} [Fintype η] [AddCommMonoid F] [Module K F]

/-- Scalar linear operations on the time or site space commute with
constant coefficient matrices acting on the ODE coordinate space. -/
def mix (M : Matrix η η K) (v : η → F) (i : η) : F := ∑ j, M i j • v j

theorem mix_commutes (L : F →ₗ[K] F) (M : Matrix η η K) (v : η → F) :
    (fun i => L (mix M v i)) = mix M (fun i => L (v i)) := by
  funext i
  simp [mix,map_sum,map_smul]

theorem mix_mul (M N : Matrix η η K) (v : η → F) :
    mix M (mix N v) = mix (M*N) v := by
  funext i
  simp only [mix,Matrix.mul_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  exact Finset.sum_comm

end Tensor

/-- Every coefficient path of retained total grade is reproduced.
The matrix multipliers on a vector-valued problem are independent of
the scalar site operations, and can be multiplied after this identity. -/
theorem graded_path_exact (X B : Matrix ι ι K) (E : K[X] →ₗ[K] (ι→K))
    (D : (ι→K) →ₗ[K] K[X]) (N w : ℕ)
    (circuit : ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
      D (matrixWord X B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G)
    (G : K[X]) (hG : G.natDegree<N)
    (l : List GradedLetter) (hl : l≠[]) (hw : pathGrade l ≤ w) :
    D (matrixWord X B (pathWord l) (E G)) =
      modelWord primitive (fun P=>Polynomial.X*P) (pathWord l) G :=
  circuit G hG _ ((pathWord_length l hl).trans_le hw)

/-- The scalar word identity lifts to each component of a vector-valued
coefficient path, including noncommuting coefficient matrices. -/
theorem graded_vector_path_exact {η : Type*} [Fintype η]
    (X B : Matrix ι ι K) (E : K[X] →ₗ[K] (ι→K))
    (D : (ι→K) →ₗ[K] K[X]) (N w : ℕ)
    (circuit : ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
      D (matrixWord X B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G)
    (G : η → K[X]) (hG : ∀ j, (G j).natDegree<N)
    (l : List GradedLetter) (hl : l≠[]) (hw : pathGrade l ≤ w)
    (M : Matrix η η K) (i : η) :
    D (∑ j, M i j • matrixWord X B (pathWord l) (E (G j))) =
      ∑ j, M i j • modelWord primitive (fun P=>Polynomial.X*P) (pathWord l) (G j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,graded_path_exact X B E D N w circuit (G j) (hG j) l hl hw]

/-- Finite sums of retained coefficient paths are reproduced as well.
The paths and their matrix coefficients can be chosen independently. -/
theorem graded_expansion_exact {η α : Type*} [Fintype η]
    (X B : Matrix ι ι K) (E : K[X] →ₗ[K] (ι→K))
    (D : (ι→K) →ₗ[K] K[X]) (N w : ℕ)
    (circuit : ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
      D (matrixWord X B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G)
    (S : Finset α) (G : α → η → K[X]) (hG : ∀ a ∈ S, ∀ j, (G a j).natDegree<N)
    (l : α → List GradedLetter) (hl : ∀ a ∈ S, l a≠[])
    (hw : ∀ a ∈ S, pathGrade (l a) ≤ w)
    (M : α → Matrix η η K) (i : η) :
    D (∑ a ∈ S, ∑ j, M a i j • matrixWord X B (pathWord (l a)) (E (G a j))) =
      ∑ a ∈ S, ∑ j, M a i j • modelWord primitive (fun P=>Polynomial.X*P) (pathWord (l a)) (G a j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact graded_vector_path_exact X B E D N w circuit (G a) (hG a ha) (l a)
    (hl a ha) (hw a ha) (M a) i

end
end RKResearch.Certified.Graded.SquareCircuit
