module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalResidue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The same live second cofactor supplies both right and inverse
left complements. Divide the already earned principal x factor,
rather than assuming a valuation equality for a small cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

theorem zero_exception_inverse_ratio (T : ValuationSubring K) (x a b z : T)
    (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (live : IsLocalRing.residue T D.cofs.k1≠0)
    (fit : D.cofs.k0=x*z) :
    ∃ I R : T, (I:K)*(1-alpha)=1 ∧ D.lam*(R:K)=D.nu ∧ D.lam≠0 ∧
      I*D.cofs.k1=z ∧ IsLocalRing.residue T R*IsLocalRing.residue T D.cofs.k1=
        IsLocalRing.residue T D.cofs.k3 := by
  let ρ:=IsLocalRing.residue T
  let q:=D.cofs
  obtain ⟨R,rv,nlam,_nb,_n0,cross,rR⟩:=D.second_residue_cofactor_ratios nx live
  have q0K : (q.k0:K)=(x:K)*(z:K):=congrArg Subtype.val fit
  change (1-alpha)*(q.k0:K)=(x:K)*(q.k1:K) at cross
  rw [q0K] at cross
  have bFit : (1-alpha)*(z:K)=(q.k1:K):=by
    apply mul_left_cancel₀ nx
    linear_combination cross
  let I:=unitQuotient T z q.k1 live
  have nq : (q.k1:K)≠0:=coe_ne_zero_of_residue_ne T q.k1 live
  have iv : (I:K)=(z:K)/(q.k1:K):=coe_unitQuotient T z q.k1 live
  have ifit : (I:K)*(1-alpha)=1:=calc
    _=((z:K)/(q.k1:K))*(1-alpha):=by rw [iv]
    _=((1-alpha)*(z:K))/(q.k1:K):=by simp only [div_eq_mul_inv];ring
    _=1:=by rw [bFit,div_self nq]
  have iz : I*q.k1=z:=by
    apply Subtype.ext
    change (I:K)*(q.k1:K)=(z:K)
    rw [iv,div_mul_cancel₀ _ nq]
  have ratio : D.lam*(R:K)=D.nu:=by rw [rv,mul_comm D.lam,div_mul_cancel₀ _ nlam]
  have rfit : ρ R*ρ q.k1=ρ q.k3:=by rw [rR,div_mul_cancel₀ _ live]
  exact ⟨I,R,ifit,ratio,nlam,iz,rfit⟩

theorem zero_beta_from_inverse (T : ValuationSubring K) (I : T) (alpha : K)
    (iv : (I:K)*(1-alpha)=1) (live : IsLocalRing.residue T I≠0) :
    ∃ B : T, (B:K)=1-alpha ∧ IsLocalRing.residue T I*IsLocalRing.residue T B=1 := by
  let B:=unitReciprocal T I live
  have bv : (B:K)=1-alpha:=by
    apply mul_left_cancel₀ (coe_ne_zero_of_residue_ne T I live)
    rw [show (B:K)=(I:K)⁻¹ from coe_unitReciprocal T I live,mul_inv_cancel₀
      (coe_ne_zero_of_residue_ne T I live),iv]
  have rr : IsLocalRing.residue T I*IsLocalRing.residue T B=1:=by
    rw [show IsLocalRing.residue T B=(IsLocalRing.residue T I)⁻¹ from residue_unitReciprocal T I live,
      mul_inv_cancel₀ live]
  exact ⟨B,bv,rr⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
