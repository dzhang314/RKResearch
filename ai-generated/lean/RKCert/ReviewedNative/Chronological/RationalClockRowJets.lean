module

public import RKCert.ReviewedNative.Chronological.RationalProperClockFirstJet
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

public section

/-! # The two normalized clock equations at an arbitrary signed grade -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K β : Type*} [Field K] [Fintype β]

private theorem parameter_zpow_degree (d : ℤ) :
    ((RatFunc.X : RatFunc K)^d).intDegree=d := by
  have nat (n : ℕ) : ((RatFunc.X : RatFunc K)^n).intDegree=(n:ℤ) := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero]; exact RatFunc.intDegree_one
    | succ n ih =>
      rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero n RatFunc.X_ne_zero)
        RatFunc.X_ne_zero,ih,RatFunc.intDegree_X,Int.natCast_succ]
  cases d with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using nat n
  | negSucc n =>
    have cast : ((n+1:ℕ):ℤ)=(n:ℤ)+1 := by simp only [Nat.cast_add,Nat.cast_one]
    rw [Int.negSucc_eq,← cast,zpow_neg,zpow_natCast,RatFunc.intDegree_inv,nat]

private theorem scale_signed_shift (f : RatFunc K) (d : ℤ) :
    let X : RatFunc K := RatFunc.X
    let σ := parameterShift (1:K)
    (σ X/X)^d*σ (X^(-d)*f)=X^(-d)*σ f := by
  intro X σ
  have Xnz : X≠0 := RatFunc.X_ne_zero
  have snz : σ X≠0 := by
    intro e
    exact Xnz (σ.injective (by rw [e,map_zero]))
  have power : (σ X/X)^d=(σ X)^d*X^(-d) := by
    rw [div_eq_mul_inv,(Commute.all _ _).mul_zpow,inv_zpow,zpow_neg]
  rw [power,map_mul,map_zpow₀,zpow_neg (σ X),zpow_neg X]
  field_simp [zpow_ne_zero d snz,zpow_ne_zero d Xnz]

private theorem clock_scale_regular {f : RatFunc K} {d : ℤ}
    (cap : f=0 ∨ f.intDegree≤d) : (((RatFunc.X : RatFunc K)^(-d))*f).intDegree≤0 := by
  rcases cap with z | h
  · rw [z,mul_zero,RatFunc.intDegree_zero]
  by_cases z : f=0
  · rw [z,mul_zero,RatFunc.intDegree_zero]
  · rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero) z,parameter_zpow_degree]
    omega

/-- The regular, normalized shifted clock row has exact first and
second reads through the original transfer's leading two residues. -/
theorem rational_clock_shift_scaled_values (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree≤0) (f : β → RatFunc K) (d : ℤ)
    (cap : ∀ i, f i=0 ∨ (f i).intDegree≤d) :
    let s := (RatFunc.X : RatFunc K)^(-d)
    let l : β → K := fun i => infinityResidue (s*f i)
    let v : β → K := fun i => infinityFirstJet (s*f i)
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    ∀ j, (s*rationalRowShift G f j).intDegree≤0 ∧
      infinityResidue (s*rationalRowShift G f j)=(l ᵥ* G₀) j ∧
      infinityFirstJet (s*rationalRowShift G f j)=((v+(d:K) • l) ᵥ* G₀+l ᵥ* G₁) j := by
  classical
  intro s l v G₀ G₁
  let σ := parameterShift (1:K)
  have fReg (i : β) : (s*f i).intDegree≤0 := clock_scale_regular (cap i)
  have data (i : β) :
      (s*σ (f i)).intDegree≤0 ∧ infinityResidue (s*σ (f i))=l i ∧
      infinityFirstJet (s*σ (f i))=v i+(d:K)*l i := by
    have h := infinityFirstJet_normalized_shift (1:K) d (fReg i)
    change (((σ (RatFunc.X : RatFunc K)/RatFunc.X)^d)*σ (s*f i)).intDegree≤0 ∧
      infinityResidue (((σ (RatFunc.X : RatFunc K)/RatFunc.X)^d)*σ (s*f i))=infinityResidue (s*f i) ∧
      infinityFirstJet (((σ (RatFunc.X : RatFunc K)/RatFunc.X)^d)*σ (s*f i))=
        infinityFirstJet (s*f i)+(d:K)*1*infinityResidue (s*f i) at h
    have transported : ((σ (RatFunc.X : RatFunc K)/RatFunc.X)^d)*σ (s*f i)=s*σ (f i) :=
      scale_signed_shift (f i) d
    rw [transported,mul_one] at h
    exact h
  let term (j i : β) := (s*σ (f i))*G i j
  have sumEq (j : β) : s*rationalRowShift G f j=∑ i, term j i := by
    change s*(∑ i, σ (f i)*G i j)=_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
  have regTerm (j i : β) : (term j i).intDegree≤0 :=
    rational_intDegree_mul_le_of_nonneg le_rfl (data i).1 (regG i j)
  have values (j : β) :
      infinityResidue (s*rationalRowShift G f j)=(l ᵥ* G₀) j ∧
      infinityFirstJet (s*rationalRowShift G f j)=((v+(d:K) • l) ᵥ* G₀+l ᵥ* G₁) j := by
    rw [sumEq j,(infinityResidue_sum Finset.univ (term j) (fun i _ => regTerm j i)).2,
      infinityFirstJet_sum Finset.univ (term j) (fun i _ => regTerm j i)]
    constructor
    · change (∑ i, infinityResidue (term j i))=∑ i, l i*G₀ i j
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change infinityResidue ((s*σ (f i))*G i j)=l i*G₀ i j
      rw [infinityResidue_mul (data i).1 (regG i j),(data i).2.1]
      congr 1
      exact (regularTransferLeading_apply G i j).symm
    · change (∑ i, infinityFirstJet (term j i)) =
        (∑ i, (v i+(d:K)*l i)*G₀ i j)+(∑ i, l i*G₁ i j)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show G₁ i j=infinityFirstJet (G i j) from regularTransferFirstJet_apply G i j]
      change infinityFirstJet ((s*σ (f i))*G i j)=
        (v i+(d:K)*l i)*G₀ i j+l i*infinityFirstJet (G i j)
      have m0 : G₀ i j=infinityResidue (G i j) := regularTransferLeading_apply G i j
      rw [infinityFirstJet_mul (data i).1 (regG i j),(data i).2.1,(data i).2.2,m0]
  intro j
  refine ⟨?_,(values j).1,(values j).2⟩
  rw [sumEq j]
  exact (infinityResidue_sum Finset.univ (term j) (fun i _ => regTerm j i)).1

/-- If a nonzero clock row of signed growth d has discrepancy
strictly below d−1, its normalized leading and first subleading
rows obey the two homogeneous transfer equations. This statement
does not need a cast guard; that is used only to contradict it. -/
theorem rational_clock_row_two_jets (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree≤0) (f : β → RatFunc K)
    (ξ : K) (d : ℤ)
    (cap : ∀ i, f i=0 ∨ (f i).intDegree≤d)
    (peak : ∃ i, f i≠0 ∧ (f i).intDegree=d)
    (lowError : ∀ i, rationalGrowthBelow (rationalRowShift G f i-RatFunc.C ξ*f i) (d-1)) :
    let s := (RatFunc.X : RatFunc K)^(-d)
    let l : β → K := fun i => infinityResidue (s*f i)
    let v : β → K := fun i => infinityFirstJet (s*f i)
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    l≠0 ∧ l ᵥ* G₀=ξ • l ∧ (v+(d:K) • l) ᵥ* G₀+l ᵥ* G₁=ξ • v := by
  classical
  intro s l v G₀ G₁
  have snz : s≠0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have ds : s.intDegree = -d := parameter_zpow_degree (-d)
  have fReg (i : β) : (s*f i).intDegree≤0 := clock_scale_regular (cap i)
  have values (j : β) : (s*rationalRowShift G f j).intDegree≤0 ∧
      infinityResidue (s*rationalRowShift G f j)=(l ᵥ* G₀) j ∧
      infinityFirstJet (s*rationalRowShift G f j)=((v+(d:K) • l) ᵥ* G₀+l ᵥ* G₁) j :=
    rational_clock_shift_scaled_values G regG f d cap j
  have l0 : l≠0 := by
    intro lz
    obtain ⟨i,fi0,fi⟩ := peak
    have deg : (s*f i).intDegree=0 := by
      rw [RatFunc.intDegree_mul snz fi0,ds,fi,neg_add_cancel]
    exact infinityResidue_ne_zero_of_degree_zero (mul_ne_zero snz fi0) deg (congrFun lz i)
  have eq (j : β) :
      infinityResidue (s*rationalRowShift G f j)=ξ*l j ∧
      infinityFirstJet (s*rationalRowShift G f j)=ξ*v j := by
    have regL := (values j).1
    have regR : (RatFunc.C ξ*(s*f j)).intDegree≤0 :=
      rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (fReg j)
    have aux := (lowError j).mul ds.le
    have below : rationalGrowthBelow (s*rationalRowShift G f j-RatFunc.C ξ*(s*f j)) (-1) := by
      have grades : d-1+(-d)=-1 := by omega
      rw [grades] at aux
      rw [show s*rationalRowShift G f j-RatFunc.C ξ*(s*f j)=
        (rationalRowShift G f j-RatFunc.C ξ*f j)*s by ring]
      exact aux
    have small : rationalGrowthBelow (s*rationalRowShift G f j-RatFunc.C ξ*(s*f j)) 0 := by
      rcases below with z | h
      · exact Or.inl z
      · exact Or.inr (by omega)
    have c0 := infinityResidue_eq_of_below_sub regL regR small
    have c1 := infinityFirstJet_eq_of_below_sub regL regR below
    rw [infinityResidue_mul (RatFunc.intDegree_C _).le (fReg j),infinityResidue_const] at c0
    rw [infinityFirstJet_mul (RatFunc.intDegree_C _).le (fReg j),infinityFirstJet_const,
      infinityResidue_const,zero_mul,zero_add] at c1
    exact ⟨c0,c1⟩
  refine ⟨l0,funext fun j => ?_,funext fun j => ?_⟩
  · exact (values j).2.1.symm.trans (eq j).1
  · exact (values j).2.2.symm.trans (eq j).2

end RKResearch.Certified.Graded.Chronological
