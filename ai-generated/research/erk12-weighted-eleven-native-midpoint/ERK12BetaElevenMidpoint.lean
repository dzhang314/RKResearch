module
public import ERK12BetaElevenGramData
public import RKCert.ReviewedNative.ERKWeightedNativeMidpoint
public import RKCert.ReviewedNative.ERKGradeFiveSurplus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch Module FiniteRootedTree Reverse
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Using the physical origin removes the constant term. Index zero
selects shift one, and index one selects shift two. -/
def betaFiveGram (K : Type*) [Field K] (s : Fin 2) : Matrix (Fin 5) (Fin 5) K :=
  fun i j=>betaValue K (s.val+1) (i.val+j.val+2)

def betaFiveGramInverse (K : Type*) [Field K] (s : Fin 2) : Matrix (Fin 5) (Fin 5) K :=
  fun i j => (BetaFiveData.inverse s i j : K)

private theorem data_fac_eq (n : ℕ) : BetaFiveData.fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [BetaFiveData.fac,Nat.factorial_succ,ih]

private theorem betaFiveGram_grid (s : Fin 2) (i j : Fin 5) :
    betaFiveGram K s i j=(BetaFiveData.grid s i j : K)/(BetaFiveData.den s : K) := by
  have h := congrArg (fun z : Int => (z:K)) (BetaFiveData.cleared_moment s i j)
  simp only [Int.cast_mul,Int.cast_natCast,data_fac_eq] at h
  change (((i.val+j.val+2-1).factorial:ℕ):K) /
    (((s.val+1+(i.val+j.val+2)).factorial:ℕ):K)=_
  rw [show i.val+j.val+2-1=i.val+j.val+1 by omega]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Int.cast_ne_zero.mpr (BetaFiveData.denominator_live s))).mpr
  rw [mul_comm ((i.val+j.val+1).factorial:K) (BetaFiveData.den s:K)]
  exact h.symm

/-- The inverse uses only the portable exact integer receipts, followed
by injection of the two known nonzero denominators into the field. -/
theorem betaFiveGram_inverse (s : Fin 2) :
    betaFiveGramInverse K s*betaFiveGram K s=1 := by
  have dn : (BetaFiveData.den s:K)≠0 := Int.cast_ne_zero.mpr (BetaFiveData.denominator_live s)
  ext i j
  apply mul_right_cancel₀ dn
  rw [Matrix.mul_apply,Finset.sum_mul]
  calc
    _ = ∑ k : Fin 5, (BetaFiveData.inverse s i k:K)*(BetaFiveData.grid s k j:K) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [betaFiveGram_grid,betaFiveGramInverse,mul_assoc,div_mul_cancel₀ _ dn]
    _ = (BetaFiveData.clearedMul s i j : K) := by
      simp [BetaFiveData.clearedMul,Fin.sum_univ_succ]
    _ = _ := by
      by_cases eq : i=j <;> simp [BetaFiveData.cleared_inverse,Matrix.one_apply,eq]

theorem betaFiveGram_kernel (s : Fin 2) (a : Fin 5→K)
    (zero : ∀ i : Fin 5,∑ j : Fin 5,a j*betaFiveGram K s i j=0) : a=0 := by
  have z : betaFiveGram K s *ᵥ a=0 := by
    ext i
    simpa only [Matrix.mulVec,dotProduct,mul_comm,Pi.zero_apply] using zero i
  have e := congrArg (fun v : Fin 5→K=>betaFiveGramInverse K s *ᵥ v) z
  simpa only [Matrix.mulVec_mulVec,betaFiveGram_inverse,Matrix.one_mulVec,
    Matrix.mulVec_zero] using e

section Finite
variable {s m r : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- The clock test on the actual coefficient column in arbitrary
degree, with the exact rooted and reflected payment exposed. -/
theorem betaProbe_coeffEval_degree (ho : HasBetaOrder m r A b)
    (q : ℕ) (a : Fin (q+1)→K) (i k : ℕ) (pay : i+k+q+1≤r) :
    reflectedProbe A b i k (coeffEval A q a)=
      betaRise K m k*(∑ j : Fin (q+1),a j*betaValue K (m+k) (j.val+1+i)) := by
  rw [coeffEval_apply,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,betaProbe_reflect ho _ i k (by rw [order_clockTree];have :=j.isLt;omega),
    order_clockTree]
  ring

/-- The genuine physical origin and five paid clock probes separate
the scalar model from the pure space for either weight shift 1 or 2. -/
theorem beta_five_coeff_sep (shift : Fin 2) (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder (shift.val+1) r A b) (paid : 10≤r) :
    ∀ a,coeffEval A 5 a∈zeroSpace A 5 → a=0 := by
  intro a h
  have o : a 0=0 := (coeffEval_origin ha 5 a).symm.trans (origin_zeroSpace ha 5 h)
  have z (i : Fin 5) : ∑ j : Fin 5,a j.succ*betaFiveGram K shift i j=0 := by
    have e := betaProbe_zeroSpace ho i.val 0 5 (by have :=i.isLt;omega) h
    change reflectedProbe A b i.val 0 (coeffEval A 5 a)=0 at e
    rw [betaProbe_coeffEval_degree ho 5 a _ _ (by have :=i.isLt;omega)] at e
    simp only [betaRise,Nat.add_zero,one_mul] at e
    rw [Fin.sum_univ_succ,o,zero_mul,zero_add] at e
    simpa only [betaFiveGram,Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  ext i
  exact Fin.cases o (congrFun (betaFiveGram_kernel shift (fun j=>a j.succ) z)) i

/-- No ordinary order or extra rank assumption is used. The native
weight-free grade-five surplus applies to the weighted separation. -/
theorem beta_five_forward_rank (shift : Fin 2) (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder (shift.val+1) r A b) (paid : 10≤r) :
    5≤finrank K (zeroSpace A 5) ∧ 11≤finrank K (treeSpace A 5) := by
  have sep := beta_five_coeff_sep shift ha ho paid
  have five := grade_five_surplus ha (PolySeparated.of_coeff sep)
  refine ⟨five,?_⟩
  rw [characteristic_zero_treeSpace,rank_coeff_sup_of_separated _ sep]
  omega

/-- At shift one, a living unit-clock axis is not in the actual grade
five bank. The extra reflected-clock payment uses shift two, exactly
through effective size eleven. The endpoint need not be chronologically
last for this scalar separation. -/
theorem beta_one_endpoint_out_five (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b)
    (paid : 11≤r) (t : Fin (s+1)) (live : b t≠0) (endpoint : reflectedClock A t=0) :
    coordinate (K:=K) t∉treeSpace A 5 := by
  intro h
  rw [characteristic_zero_treeSpace] at h
  obtain ⟨_,⟨a,rfl⟩,d,hd,eq⟩ := Submodule.mem_sup.mp h
  have t0 : t≠0 := by
    intro e
    subst t
    have c : nodes A 0=0 := by
      change (∑ j, A 0 j*1)=0
      exact Finset.sum_eq_zero fun j _=>by rw [ha 0 j (Fin.zero_le j),zero_mul]
    change (1:K)-nodes A 0=0 at endpoint
    rw [c,sub_zero] at endpoint
    exact one_ne_zero endpoint
  have ez : coordinate (K:=K) t 0=0 :=
    @Pi.single_eq_of_ne (Fin (s+1)) (fun _=>K) _ (Classical.decEq _) _ _ (Ne.symm t0) (1:K)
  have a0 : a 0=0 := by
    have o := congrFun eq 0
    rw [Pi.add_apply,coeffEval_origin ha,(show d 0=0 from origin_zeroSpace ha 5 hd),add_zero,ez] at o
    exact o
  have z (i : Fin 5) : ∑ j : Fin 5,a j.succ*betaFiveGram K 1 i j=0 := by
    have probeq := congrArg (reflectedProbe A b i.val 1) eq
    rw [map_add,betaProbe_coeffEval_degree ho 5 a _ _ (by have :=i.isLt;omega)] at probeq
    have dz : reflectedProbe A b i.val 1 d=0 :=
      betaProbe_zeroSpace ho i.val 1 5 (by have :=i.isLt;omega) hd
    have tz : reflectedProbe A b i.val 1 (coordinate (K:=K) t)=0 := by
      simp only [reflectedProbe,row_coordinate,endpoint,pow_one,mul_zero]
    rw [dz,add_zero,tz,betaRise,betaRise,Nat.add_zero,one_mul,Fin.sum_univ_succ,a0,
      zero_mul,zero_add] at probeq
    have e := (mul_eq_zero.mp probeq).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    simpa only [betaFiveGram,Fin.val_succ,Fin.val_one,Nat.reduceAdd,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  have az : a=0 := by
    ext i
    exact Fin.cases a0 (congrFun (betaFiveGram_kernel 1 (fun j=>a j.succ) z)) i
  rw [az,map_zero,zero_add] at eq
  have f : reflectedProbe A b 0 0 (coordinate (K:=K) t)=0 :=
    eq ▸ betaProbe_zeroSpace ho 0 0 5 (by omega) hd
  simp only [reflectedProbe,row_coordinate,pow_zero,mul_one] at f
  exact live f

end Finite

#print axioms betaFiveGram_inverse
#print axioms betaProbe_coeffEval_degree
#print axioms beta_five_coeff_sep
#print axioms beta_five_forward_rank
#print axioms beta_one_endpoint_out_five

end
end RKResearch.Certified.Graded.WeightedNative
end
