module

public import RKCert.ReviewedNative.Chronological.RationalProperLeadingMatrix
public import RKCert.ReviewedNative.Chronological.RationalInfinityFirstJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

/-! # The first jet of the degree-two proper clock transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K ι β : Type*} [Field K] [Fintype β]

/-- The coefficient of X on the same proper-clock rows on which the
quadratic leading matrix is defined. -/
noncomputable def properQuadraticFirstJet (clk : ι → K) (U : Matrix ι β (RatFunc K)) :
    Matrix {i : ι // clk i ≠ 0} β K :=
  Matrix.of fun i j => infinityFirstJet (quadraticGrowthScale K * U i.val j)

/-- The coefficient of X⁻¹ of the very same regular transfer matrix. -/
noncomputable def regularTransferFirstJet (G : Matrix β β (RatFunc K)) : Matrix β β K :=
  G.map infinityFirstJet

omit [Fintype β] in
/-- Entry formula for the first residue of the same transfer. -/
@[simp] theorem regularTransferFirstJet_apply (G : Matrix β β (RatFunc K)) (i j : β) :
    regularTransferFirstJet G i j=infinityFirstJet (G i j) := by
  rw [regularTransferFirstJet,Matrix.map_apply]

private theorem scaleReg {f : RatFunc K} (hf : f.intDegree≤2) :
    (quadraticGrowthScale K*f).intDegree≤0 :=
  rational_intDegree_mul_le_of_nonneg (by decide : 0≤(-2:ℤ)+2)
    quadraticGrowthScale_intDegree.le hf

private theorem quadratic_firstJet_shift {f : RatFunc K} (hf : f.intDegree≤2) :
    infinityResidue (quadraticGrowthScale K * parameterShift (1:K) f) =
      infinityResidue (quadraticGrowthScale K*f) ∧
    infinityFirstJet (quadraticGrowthScale K * parameterShift (1:K) f) =
      infinityFirstJet (quadraticGrowthScale K*f)+2*infinityResidue (quadraticGrowthScale K*f) := by
  let X : RatFunc K := RatFunc.X
  let σ := parameterShift (1:K)
  let S := quadraticGrowthScale K
  have xnz : X≠0 := RatFunc.X_ne_zero
  have snz : σ X≠0 := by
    intro h
    apply xnz
    exact σ.injective (by rw [h,map_zero])
  have eq : (σ X/X)^(2:ℤ)*σ (S*f)=S*σ f := by
    rw [show S=X⁻¹*X⁻¹ from quadraticGrowthScale_eq K]
    rw [show (2:ℤ)=((2:ℕ):ℤ) from rfl,zpow_natCast,map_mul,map_mul,map_inv₀]
    field_simp [xnz,snz]
  obtain ⟨_,lead,first⟩ := infinityFirstJet_normalized_shift (1:K) 2 (scaleReg hf)
  change infinityResidue ((σ X/X)^(2:ℤ)*σ (S*f))=infinityResidue (S*f) at lead
  change infinityFirstJet ((σ X/X)^(2:ℤ)*σ (S*f))=infinityFirstJet (S*f)+
    ((2:ℤ):K)*1*infinityResidue (S*f) at first
  rw [eq] at lead
  rw [eq,Int.cast_ofNat,mul_one] at first
  exact ⟨lead,first⟩

/-- The first subleading equation of the same clock transfer.
In a degree-two normalization a regular discrepancy, including any
regular rank-one pivot correction, has zero constant and first jet.
No diagonalization of the constant transfer matrix is assumed. -/
theorem proper_quadratic_first_jet
    (clk : ι → K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree≤0)
    (shift : ∀ i, rationalRowShift G (U i)-clk i • U i∈regularRationalRows K β)
    (cap : ∀ i, clk i≠0 → ∀ j, (U i j).intDegree≤2) :
    let U₂ := properQuadraticLeading clk U
    let V₁ := properQuadraticFirstJet clk U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    ∀ i j, ((V₁+(2:K) • U₂)*G₀ + U₂*G₁) i j=clk i.val*V₁ i j := by
  classical
  intro U₂ V₁ G₀ G₁ i j
  let S := quadraticGrowthScale K
  let σ := parameterShift (1:K)
  let term (k : β) := (S*σ (U i.val k))*G k j
  have usReg (k : β) : (S*σ (U i.val k)).intDegree≤0 :=
    scaleReg (by rw [parameterShift_intDegree]; exact cap i.val i.property k)
  have regTerm (k : β) : (term k).intDegree≤0 :=
    rational_intDegree_mul_le_of_nonneg le_rfl (usReg k) (regG k j)
  have sumEq : S*rationalRowShift G (U i.val) j=∑ k, term k := by
    change S*(∑ k, σ (U i.val k)*G k j)=_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
  have leftReg : (S*rationalRowShift G (U i.val) j).intDegree≤0 := by
    rw [sumEq]
    exact (infinityResidue_sum Finset.univ term (fun k _ => regTerm k)).1
  have uReg : (S*U i.val j).intDegree≤0 := scaleReg (cap i.val i.property j)
  have rightReg : (S*(RatFunc.C (clk i.val)*U i.val j)).intDegree≤0 := by
    rw [mul_left_comm]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le uReg
  have error := (mem_regularRationalRows _).mp (shift i.val) j
  rw [Pi.sub_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul] at error
  have smallS : rationalGrowthBelow S (-1) := Or.inr
    (show (quadraticGrowthScale K).intDegree < -1 by rw [quadraticGrowthScale_intDegree]; decide)
  have err : rationalGrowthBelow
      (S*rationalRowShift G (U i.val) j-S*(RatFunc.C (clk i.val)*U i.val j)) (-1) := by
    rw [← mul_sub]
    simpa only [add_zero] using smallS.mul error
  have rhs : infinityFirstJet (S*(RatFunc.C (clk i.val)*U i.val j))=clk i.val*V₁ i j := by
    rw [mul_left_comm,infinityFirstJet_mul (RatFunc.intDegree_C _).le uReg,
      infinityFirstJet_const,zero_mul,zero_add,infinityResidue_const]
    rfl
  have lhs : ((V₁+(2:K) • U₂)*G₀+U₂*G₁) i j =
      infinityFirstJet (S*rationalRowShift G (U i.val) j) := by
    rw [sumEq,infinityFirstJet_sum Finset.univ term (fun k _ => regTerm k)]
    change (∑ k, (V₁ i k+2*U₂ i k)*G₀ k j)+(∑ k, U₂ i k*G₁ k j)=_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    obtain ⟨lead,sublead⟩ := quadratic_firstJet_shift (cap i.val i.property k)
    have row2 : U₂ i k=infinityResidue (S*U i.val k) :=
      properQuadraticLeading_apply clk U i k
    have m0 : G₀ k j=infinityResidue (G k j) := regularTransferLeading_apply G k j
    rw [row2,m0]
    change (infinityFirstJet (S*U i.val k)+2*infinityResidue (S*U i.val k))*infinityResidue (G k j)+
      infinityResidue (S*U i.val k)*infinityFirstJet (G k j) =
        infinityFirstJet ((S*σ (U i.val k))*G k j)
    rw [infinityFirstJet_mul (usReg k) (regG k j),lead,sublead]
  exact lhs.trans ((infinityFirstJet_eq_of_below_sub leftReg rightReg err).trans rhs)

/-- The first jet on a matching clock reads minus twice that
clock on each genuine right eigendirection of the leading transfer. -/
theorem proper_clock_first_jet_matching {J : Type*} (clk : J → K) (U V : Matrix J β K)
    (G₀ G₁ : Matrix β β K)
    (jet : ∀ i j, ((V+(2:K) • U)*G₀+U*G₁) i j=clk i*V i j)
    (ξ : K) (z : β → K) (eig : G₀ *ᵥ z=ξ • z)
    (i : J) (matchClock : clk i=ξ) :
    (U *ᵥ (G₁ *ᵥ z)) i=-(2*ξ)*(U *ᵥ z) i := by
  have sum : (∑ j, ((V+(2:K) • U)*G₀+U*G₁) i j*z j) =
      ∑ j, (clk i*V i j)*z j :=
    Finset.sum_congr rfl fun j _ => congrArg (fun x => x*z j) (jet i j)
  have r : (∑ j, (clk i*V i j)*z j)=clk i*(V *ᵥ z) i := by
    change (∑ j, (clk i*V i j)*z j)=clk i*(∑ j, V i j*z j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  change (((V+(2:K) • U)*G₀+U*G₁) *ᵥ z) i=_ at sum
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,eig,
    Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.smul_mulVec,r,matchClock] at sum
  change ξ*((V *ᵥ z) i+2*(U *ᵥ z) i)+(U *ᵥ (G₁ *ᵥ z)) i=ξ*(V *ᵥ z) i at sum
  calc
    _ = ξ*(V *ᵥ z) i-ξ*((V *ᵥ z) i+2*(U *ᵥ z) i) := by
      rw [← sum,add_sub_cancel_left]
    _ = _ := by ring

end RKResearch.Certified.Graded.Chronological
