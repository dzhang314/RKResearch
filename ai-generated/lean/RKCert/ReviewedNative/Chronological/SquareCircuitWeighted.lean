module
public import RKCert.ReviewedNative.Chronological.SquareCircuitLocal

@[expose] public section
namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial Matrix
open scoped BigOperators Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem weightedJet_shiftedApply (d n : ℕ) (S : Finset K) (w : K→K)
    (H P : K[X]) (hn : n≤d) :
    weightedJet d S w (shiftedApply d H ((primitive^[n]) P)) =
      ∑ x∈S,H.eval x*(w x*jet (d-n) x P) := by
  unfold shiftedApply
  rw [map_sum]
  simp only [map_smul,weightedJet_shifted d _ n S w P hn,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [eval_eq_sum_range,Finset.sum_mul,mul_assoc]

/-- Weighted form of the differential-to-normal-order relation. -/
theorem weighted_differential_annihilator (d : ℕ) (S : Finset K) (w : K→K)
    (F : ℕ→K[X]) (P : K[X]) :
    (∑ j∈Finset.range (d+1),
      weightedJet d S w (shiftedApply d (F j) ((primitive^[d-j]) P))) =
      ∑ x∈S,w x*(differentialApply d F P).eval x := by
  trans ∑ j∈Finset.range (d+1), ∑ x∈S,(F j).eval x*(w x*jet j x P)
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [weightedJet_shiftedApply d (d-j) S w (F j) P (by omega),show d-(d-j)=j by omega]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [differentialApply,eval_finsetSum,eval_mul,jet,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem weighted_differentialTable_eval (d : ℕ) (S : Finset K) (w : K→K)
    (F : ℕ→K[X]) (G : K[X]) (degree : ∀j≤d,(F j).natDegree≤j) :
    tableEval d (weightedJet d S w) G (differentialTable d F) =
      ∑ x∈S,w x*(differentialApply d F G).eval x := by
  rw [differentialTable,map_sum,←weighted_differential_annihilator]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact shiftedTable_eval d (d-j) (weightedJet d S w) (F j) G
    (by have := degree j (by omega); omega)

/-- The batch annihilators need not belong to one pencil: only monicity,
the degree restriction, and the common weighted functional matter. -/
theorem exists_weighted_physical_circuit {d W N L n : ℕ}
    (S : Finset K) (card : S.card=d) (w : K→K) (hw : ∀x∈S,w x≠0)
    (F : ℕ→ℕ→K[X]) (degree : ∀t j,j≤d → (F t j).natDegree≤j)
    (annih : ∀ t G, G.natDegree<L →
      ∑ x∈S,w x*(differentialApply d (F t) G).eval x=0)
    (monic : ∀ t,(F t d).coeff d=1)
    (budget : N+W≤L+d+1) (window : W=n+2*d) (hdegree : N+n≤d*(d+1))
    (x : Fin W→Fin d→K) (distinct : Function.Injective (clocks x))
    (split : ∀ t j,(F t.val d).eval (x t j)=0) :
    ∃ B : Matrix (Coord W d) (Coord W d) K, (∀ i j,i≤j→B i j=0) ∧
      ∃ E : K[X] →ₗ[K] (Coord W d→K), ∃ D : (Coord W d→K)→ₗ[K] K[X],
        ∀ G : K[X],G.natDegree<N → ∀ bs : List Bool,bs.length≤n →
          D (matrixWord (diagonal (clocks x)) B bs (E G))=
            modelWord primitive (fun P=>Polynomial.X*P) bs G := by
  let T := fun t=>differentialTable d (F t)
  have hmonic (t : ℕ) : T t 0 d=1 := by
    rw [show T t=differentialTable d (F t) from rfl,differentialTable_clock,monic]
  have hzero (t : ℕ) (G : K[X]) (hG : G.natDegree<L) :
      tableEval d (weightedJet d S w) G (T t)=0 := by
    rw [show T t=differentialTable d (F t) from rfl,weighted_differentialTable_eval]
    · exact annih t G hG
    · exact degree t
  have hrec := recovery_of_tables d L (weightedJet d S w) T hmonic hzero
  have hker : (terminalRead d W n (N+n) (weightedJet d S w)).ker=⊥ :=
    terminalRead_ker_of_separation (weightedJet d S w) window
      (fun P hP=>weighted_normal_moments_separate S card w hw P (hP.trans_le hdegree))
  apply exists_physical_square_circuit_of_ker (weightedJet d S w) _ _ hrec budget hker x distinct
  intro t j
  rw [root_of_monic_feedback d (F t.val d) (x t j) (degree t.val d le_rfl)
    (monic t.val) (split t j)]
  apply Finset.sum_congr rfl
  intro k _
  rw [show T t.val 0 k=differentialTable d (F t.val) 0 k from rfl,differentialTable_clock]

end
end RKResearch.Certified.Graded.SquareCircuit
