module
public import RKCert.ReviewedNative.ERKWeightedNativeMoments
public import RKCert.ReviewedNative.OptionalTerminalMark
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Exact weighted rank-four separation and the last-active refund -/
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch FiniteRootedTree Reverse Module
open scoped Matrix FiniteRootedTree
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The weighted degree-four Cauchy/Beta matrix on polynomials with
zero origin. The only shifts needed by the ERK11 detector are 0–3. -/
def betaFour (K : Type*) [Field K] (m : ℕ) : Matrix (Fin 4) (Fin 4) K :=
  fun i j=>betaValue K m (i.val+j.val+2)

private def betaFourInverse (K : Type*) [Field K] (m : ℕ) : Matrix (Fin 4) (Fin 4) K := fun i j=>
  ((match m with
  | 0 => ![![200,-1200,2100,-1120],![-1200,8100,-15120,8400],
      ![2100,-15120,29400,-16800],![-1120,8400,-16800,9800]]
  | 1 => ![![300,-2100,4200,-2520],![-2100,16800,-36120,22680],
      ![4200,-36120,81480,-52920],![-2520,22680,-52920,35280]]
  | 2 => ![![840,-6720,15120,-10080],![-6720,62160,-151200,105840],
      ![15120,-151200,388080,-282240],![-10080,105840,-282240,211680]]
  | _ => ![![3360,-30240,75600,-55440],![-30240,317520,-861840,665280],
      ![75600,-861840,2479680,-1995840],![-55440,665280,-1995840,1663200]]
  : Fin 4→Fin 4→ℤ) i j : K)

set_option maxHeartbeats 3500000 in
private lemma betaFour_inverse_valid (m : ℕ) (small : m≤3) :
    betaFourInverse K m*betaFour K m = 1 := by
  have mcases : m=0 ∨ m=1 ∨ m=2 ∨ m=3 := by omega
  rcases mcases with rfl|rfl|rfl|rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [betaFourInverse,betaFour,betaValue,Matrix.mul_apply,Matrix.one_apply,
      Fin.sum_univ_succ,Nat.factorial_succ]

private lemma betaFour_kernel (m : ℕ) (small : m≤3) (a : Fin 4→K)
    (zero : ∀ i : Fin 4,∑ j : Fin 4,a j*betaFour K m i j=0) : a=0 := by
  have z : betaFour K m *ᵥ a=0 := by
    ext i
    simpa only [Matrix.mulVec,dotProduct,mul_comm,Pi.zero_apply] using zero i
  have e := congrArg (fun v : Fin 4→K=>betaFourInverse K m *ᵥ v) z
  simpa only [Matrix.mulVec_mulVec,betaFour_inverse_valid m small,Matrix.one_mulVec,
    Matrix.mulVec_zero] using e

section Finite
variable {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {m r : ℕ}

lemma betaProbe_zeroSpace (ho : HasBetaOrder m r A b) (a k j : ℕ) (pay : a+k+j+1≤r) :
    zeroSpace A j≤(reflectedProbe A b a k).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,e,ht,rfl⟩
  change reflectedProbe A b a k (normTree A t-normTree A u)=0
  rw [map_sub,betaProbe_reflect ho t a k (by omega),
    betaProbe_reflect ho u a k (by rw [←e];omega),e,sub_self]

lemma betaProbe_coeffEval (ho : HasBetaOrder m r A b) (a : Fin 5→K) (i k : ℕ) (pay : i+k+5≤r) :
    reflectedProbe A b i k (coeffEval A 4 a)=
      betaRise K m k*(∑ j : Fin 5,a j*betaValue K (m+k) (j.val+1+i)) := by
  rw [coeffEval_apply,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,betaProbe_reflect ho _ i k (by rw [order_clockTree];have :=j.isLt;omega),
    order_clockTree]
  ring

lemma beta_mid_coeff_sep (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m r A b)
    (small : m≤3) (pay : 8≤r) :
    ∀ a,coeffEval A 4 a∈zeroSpace A 4 → a=0 := by
  intro a h
  have o : a 0=0 := (coeffEval_origin ha 4 a).symm.trans (origin_zeroSpace ha 4 h)
  have z (i : Fin 4) : ∑ j : Fin 4,a j.succ*betaFour K m i j=0 := by
    have e := betaProbe_zeroSpace ho i.val 0 4 (by have :=i.isLt;omega) h
    change reflectedProbe A b i.val 0 (coeffEval A 4 a)=0 at e
    rw [betaProbe_coeffEval ho a _ _ (by have :=i.isLt;omega),betaRise,Nat.add_zero,one_mul,
      Fin.sum_univ_succ,o,zero_mul,zero_add] at e
    simpa only [betaFour,Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  ext i
  exact Fin.cases o (congrFun (betaFour_kernel m small (fun j=>a j.succ) z)) i

/-- Characteristic zero permits the native polynomial/defect splitting
without assuming the ordinary output is exact. -/
lemma characteristic_zero_treeSpace (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (q : ℕ) :
    treeSpace A q=(coeffEval A q).range⊔zeroSpace A q := by
  apply le_antisymm _ (sup_le ?_ (zeroSpace_le_treeSpace A q))
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    have hpos := t.order.pos
    let j : Fin (q+1) := ⟨(t.order:ℕ)-1,by omega⟩
    have horder : t.order=(clockTree j.val).order := by
      apply PNat.eq
      rw [order_clockTree]
      dsimp [j]
      omega
    let B := (coeffEval A q).range⊔zeroSpace A q
    have k : normTree A (clockTree j.val)∈B :=
      (show (coeffEval A q).range≤B from le_sup_left) ⟨_,coeffEval_single A q j⟩
    have d : normTree A t-normTree A (clockTree j.val)∈B :=
      (show zeroSpace A q≤B from le_sup_right) (normDiff_mem A _ _ horder ht)
    have z : normTree A t∈B := by simpa using B.add_mem d k
    exact (B.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr t.forestFactorial.ne_zero))).mp z
  · rintro _ ⟨a,rfl⟩
    exact coeffEval_mem_treeSpace A _ a

/-- A weighted last-active endpoint is not a tree column in grade four;
the one-reflected-clock matrix is exact through rooted size nine. -/
theorem beta_endpoint_out (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m r A b)
    (small : m≤2) (paid : 9≤r) (t : Fin (s+1)) (live : b t≠0) (endpoint : reflectedClock A t=0) :
    coordinate (K:=K) t∉treeSpace A 4 := by
  intro h
  rw [characteristic_zero_treeSpace] at h
  obtain ⟨_,⟨a,rfl⟩,d,hd,eq⟩ := Submodule.mem_sup.mp h
  have t0 : t≠0 := by
    intro e
    subst t
    have h (j : Fin (s+1)) : A 0 j=0 := ha 0 j (Fin.zero_le _)
    have c : nodes A 0=0 := by simp [nodes,Matrix.mulVec,dotProduct,h]
    change (1:K)-nodes A 0=0 at endpoint
    rw [c,sub_zero] at endpoint
    exact one_ne_zero endpoint
  have ez : coordinate (K:=K) t 0=0 :=
    @Pi.single_eq_of_ne (Fin (s+1)) (fun _=>K) _ (Classical.decEq _) _ _ (Ne.symm t0) (1:K)
  have a0 : a 0=0 := by
    have o := congrFun eq 0
    rw [Pi.add_apply,coeffEval_origin ha,(show d 0=0 from origin_zeroSpace ha 4 hd),add_zero,ez] at o
    exact o
  have z (i : Fin 4) : ∑ j : Fin 4,a j.succ*betaFour K (m+1) i j=0 := by
    have probeq := congrArg (reflectedProbe A b i.val 1) eq
    rw [map_add,betaProbe_coeffEval ho a _ _ (by have :=i.isLt;omega)] at probeq
    have dz : reflectedProbe A b i.val 1 d=0 :=
      betaProbe_zeroSpace ho i.val 1 4 (by have :=i.isLt;omega) hd
    have tz : reflectedProbe A b i.val 1 (coordinate (K:=K) t)=0 := by
      simp only [reflectedProbe,row_coordinate,endpoint,pow_one,mul_zero]
    rw [dz,add_zero,tz,betaRise,betaRise,Nat.add_zero,one_mul,Fin.sum_univ_succ,a0,
      zero_mul,zero_add] at probeq
    have e := (mul_eq_zero.mp probeq).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    simpa only [betaFour,Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  have az : a=0 := by
    ext i
    exact Fin.cases a0 (congrFun (betaFour_kernel (m+1) (by omega) (fun j=>a j.succ) z)) i
  rw [az,map_zero,zero_add] at eq
  have f : reflectedProbe A b 0 0 (coordinate (K:=K) t)=0 :=
    eq ▸ betaProbe_zeroSpace ho 0 0 4 (by omega) hd
  simp only [reflectedProbe,row_coordinate,pow_zero,mul_one] at f
  exact live f

end Finite
end
end RKResearch.Certified.Graded.WeightedNative
