module

public import RKCert.ReviewedNative.Chronological.RationalInfinityFirstJet

public section

/-! # Constant and first residues of regular matrix identities -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K I J L : Type*} [Field K]

/-- Both retained coefficients commute with adding regular matrices. -/
theorem regularMatrix_add_jets (A B : Matrix I J (RatFunc K))
    (ha : ∀ i j, (A i j).intDegree≤0) (hb : ∀ i j, (B i j).intDegree≤0) :
    (∀ i j, ((A+B) i j).intDegree≤0) ∧
    (A+B).map infinityResidue=A.map infinityResidue+B.map infinityResidue ∧
    (A+B).map infinityFirstJet=A.map infinityFirstJet+B.map infinityFirstJet := by
  refine ⟨fun i j => rational_intDegree_add_le_of_nonneg le_rfl (ha i j) (hb i j),?_,?_⟩
  · ext i j
    exact infinityResidue_add (ha i j) (hb i j)
  · ext i j
    exact infinityFirstJet_add (ha i j) (hb i j)

/-- Both retained coefficients commute with subtracting regular matrices. -/
theorem regularMatrix_sub_jets (A B : Matrix I J (RatFunc K))
    (ha : ∀ i j, (A i j).intDegree≤0) (hb : ∀ i j, (B i j).intDegree≤0) :
    (∀ i j, ((A-B) i j).intDegree≤0) ∧
    (A-B).map infinityResidue=A.map infinityResidue-B.map infinityResidue ∧
    (A-B).map infinityFirstJet=A.map infinityFirstJet-B.map infinityFirstJet := by
  have nb (i : I) (j : J) : ((-B) i j).intDegree≤0 := by
    rw [Matrix.neg_apply,RatFunc.intDegree_neg]
    exact hb i j
  have reg := regularMatrix_add_jets A (-B) ha nb
  have parts (f : RatFunc K) (hf : f.intDegree≤0) :
      infinityResidue (-f)= -infinityResidue f ∧ infinityFirstJet (-f)= -infinityFirstJet f := by
    have neg : (-f).intDegree≤0 := by rwa [RatFunc.intDegree_neg]
    have a := infinityResidue_add hf neg
    have b := infinityFirstJet_add hf neg
    rw [add_neg_cancel,infinityResidue_eq_zero_of_below (Or.inl rfl : rationalGrowthBelow (0 : RatFunc K) 0)] at a
    rw [add_neg_cancel,← map_zero RatFunc.C,infinityFirstJet_const] at b
    exact ⟨eq_neg_of_add_eq_zero_right a.symm,eq_neg_of_add_eq_zero_right b.symm⟩
  refine ⟨by simpa only [sub_eq_add_neg] using reg.1,?_,?_⟩
  · rw [sub_eq_add_neg,reg.2.1,sub_eq_add_neg]
    apply congrArg (fun Z => A.map infinityResidue+Z)
    ext i j
    exact (parts _ (hb i j)).1
  · rw [sub_eq_add_neg,reg.2.2,sub_eq_add_neg]
    apply congrArg (fun Z => A.map infinityFirstJet+Z)
    ext i j
    exact (parts _ (hb i j)).2

/-- Regular matrix multiplication obeys the ordinary two-coefficient product rule. -/
theorem regularMatrix_mul_jets [Fintype J] (A : Matrix I J (RatFunc K))
    (B : Matrix J L (RatFunc K))
    (ha : ∀ i j, (A i j).intDegree≤0) (hb : ∀ i j, (B i j).intDegree≤0) :
    (∀ i j, ((A*B) i j).intDegree≤0) ∧
    (A*B).map infinityResidue=A.map infinityResidue*B.map infinityResidue ∧
    (A*B).map infinityFirstJet=
      A.map infinityFirstJet*B.map infinityResidue+A.map infinityResidue*B.map infinityFirstJet := by
  classical
  have h (i : I) (j : L) (k : J) : (A i k*B k j).intDegree≤0 :=
    rational_intDegree_mul_le_of_nonneg le_rfl (ha i k) (hb k j)
  refine ⟨fun i j => (infinityResidue_sum Finset.univ (fun k => A i k*B k j)
    (fun k _ => h i j k)).1,?_,?_⟩
  · ext i j
    change infinityResidue (∑ k, A i k*B k j)=∑ k, infinityResidue (A i k)*infinityResidue (B k j)
    rw [(infinityResidue_sum Finset.univ (fun k => A i k*B k j) (fun k _ => h i j k)).2]
    exact Finset.sum_congr rfl (fun k _ => infinityResidue_mul (ha i k) (hb k j))
  · ext i j
    change infinityFirstJet (∑ k, A i k*B k j)=
      (∑ k, infinityFirstJet (A i k)*infinityResidue (B k j))+
        ∑ k, infinityResidue (A i k)*infinityFirstJet (B k j)
    rw [infinityFirstJet_sum Finset.univ (fun k => A i k*B k j) (fun k _ => h i j k),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => infinityFirstJet_mul (ha i k) (hb k j))

/-- Scalar extension of a constant matrix has precisely its given constant term. -/
theorem regularMatrix_constant_jets (A : Matrix I J K) :
    let B := A.map (algebraMap K (RatFunc K))
    (∀ i j, (B i j).intDegree≤0) ∧
    B.map infinityResidue=A ∧ B.map infinityFirstJet=0 := by
  intro B
  refine ⟨?_,?_,?_⟩
  · intro i j
    change ((algebraMap K (RatFunc K)) (A i j)).intDegree≤0
    rw [RatFunc.algebraMap_eq_C,RatFunc.intDegree_C]
  · ext i j
    change infinityResidue ((algebraMap K (RatFunc K)) (A i j))=A i j
    rw [RatFunc.algebraMap_eq_C,infinityResidue_const]
  · ext i j
    change infinityFirstJet ((algebraMap K (RatFunc K)) (A i j))=0
    rw [RatFunc.algebraMap_eq_C,infinityFirstJet_const]

/-- A parameter shift preserves both retained coefficients of a regular matrix. -/
theorem regularMatrix_shift_jets (a : K) (A : Matrix I J (RatFunc K))
    (reg : ∀ i j, (A i j).intDegree≤0) :
    let B := A.map (parameterShift a)
    (∀ i j, (B i j).intDegree≤0) ∧
      B.map infinityResidue=A.map infinityResidue ∧
      B.map infinityFirstJet=A.map infinityFirstJet := by
  intro B
  refine ⟨fun i j => ?_,?_,?_⟩
  · change (parameterShift a (A i j)).intDegree≤0
    rw [parameterShift_intDegree]
    exact reg i j
  · ext i j
    exact infinityResidue_shift a (reg i j)
  · ext i j
    exact infinityFirstJet_shift a (reg i j)

/-- Scaling down by one grade moves the constant term into the first jet. -/
theorem regularMatrix_inverse_scale_jets (A : Matrix I J (RatFunc K))
    (reg : ∀ i j, (A i j).intDegree≤0) :
    let B := (RatFunc.X : RatFunc K)⁻¹ • A
    (∀ i j, (B i j).intDegree≤0) ∧
      B.map infinityResidue=0 ∧ B.map infinityFirstJet=A.map infinityResidue := by
  intro B
  let s : RatFunc K := RatFunc.X⁻¹
  have ds : s.intDegree=-1 := by
    change ((RatFunc.X : RatFunc K)⁻¹).intDegree=-1
    rw [RatFunc.intDegree_inv,RatFunc.intDegree_X]
  have rs : s.intDegree≤0 := ds.trans_le (by decide)
  have sz : infinityResidue s=0 := infinityResidue_eq_zero_of_below (Or.inr (ds.trans_lt (by decide)))
  have sj : infinityFirstJet s=1 := by
    rw [infinityFirstJet_entry,sz,map_zero,sub_zero]
    change infinityResidue ((RatFunc.X : RatFunc K)*(RatFunc.X : RatFunc K)⁻¹)=1
    rw [mul_inv_cancel₀ RatFunc.X_ne_zero,← map_one RatFunc.C,infinityResidue_const]
  refine ⟨fun i j => ?_,?_,?_⟩
  · change (s*A i j).intDegree≤0
    exact rational_intDegree_mul_le_of_nonneg le_rfl rs (reg i j)
  · ext i j
    change infinityResidue (s*A i j)=0
    rw [infinityResidue_mul rs (reg i j),sz,zero_mul]
  · ext i j
    change infinityFirstJet (s*A i j)=infinityResidue (A i j)
    rw [infinityFirstJet_mul rs (reg i j),sj,sz,zero_mul,one_mul,add_zero]

/-- A constant column times a regular row transports each coefficient of that row literally. -/
theorem regularMatrix_const_outer_jets (d : I → K) (l : J → RatFunc K)
    (reg : ∀ j, (l j).intDegree≤0) :
    let A := vecMulVec ((algebraMap K (RatFunc K)) ∘ d) l
    (∀ i j, (A i j).intDegree≤0) ∧
      A.map infinityResidue=vecMulVec d (infinityResidue ∘ l) ∧
      A.map infinityFirstJet=vecMulVec d (infinityFirstJet ∘ l) := by
  intro A
  refine ⟨fun i j => ?_,?_,?_⟩
  · change (((algebraMap K (RatFunc K)) (d i))*l j).intDegree≤0
    rw [RatFunc.algebraMap_eq_C]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (reg j)
  · ext i j
    change infinityResidue (((algebraMap K (RatFunc K)) (d i))*l j)=d i*infinityResidue (l j)
    rw [RatFunc.algebraMap_eq_C,infinityResidue_mul (RatFunc.intDegree_C _).le (reg j),
      infinityResidue_const]
  · ext i j
    change infinityFirstJet (((algebraMap K (RatFunc K)) (d i))*l j)=d i*infinityFirstJet (l j)
    rw [RatFunc.algebraMap_eq_C,infinityFirstJet_mul (RatFunc.intDegree_C _).le (reg j),
      infinityFirstJet_const,infinityResidue_const,zero_mul,zero_add]

/-- A constant matrix factors out of both retained coefficients. -/
theorem regularMatrix_constant_read_jets [Fintype J] (Q : Matrix I J K)
    (A : Matrix J L (RatFunc K)) (reg : ∀ i j, (A i j).intDegree≤0) :
    let B := Q.map (algebraMap K (RatFunc K))*A
    (∀ i j, (B i j).intDegree≤0) ∧
      B.map infinityResidue=Q*A.map infinityResidue ∧
      B.map infinityFirstJet=Q*A.map infinityFirstJet := by
  intro B
  obtain ⟨regQ,q₀,q₁⟩ := regularMatrix_constant_jets Q
  have eq := regularMatrix_mul_jets (Q.map (algebraMap K (RatFunc K))) A regQ reg
  rw [q₀,q₁,Matrix.zero_mul,zero_add] at eq
  exact eq

/-- Translating a regular state and applying the same regular transfer
gives its two coefficient products. -/
theorem regularMatrix_transfer_jets [Fintype J] (a : K)
    (A : Matrix I J (RatFunc K)) (G : Matrix J L (RatFunc K))
    (regA : ∀ i j, (A i j).intDegree≤0) (regG : ∀ i j, (G i j).intDegree≤0) :
    let B := A.map (parameterShift a)*G
    (∀ i j, (B i j).intDegree≤0) ∧
      B.map infinityResidue=A.map infinityResidue*G.map infinityResidue ∧
      B.map infinityFirstJet=A.map infinityFirstJet*G.map infinityResidue+
        A.map infinityResidue*G.map infinityFirstJet := by
  intro B
  obtain ⟨regS,s₀,s₁⟩ := regularMatrix_shift_jets a A regA
  have eq := regularMatrix_mul_jets (A.map (parameterShift a)) G regS regG
  rw [s₀,s₁] at eq
  exact eq

end RKResearch.Certified.Graded.Chronological
