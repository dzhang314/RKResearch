module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearClocks
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentLinearMiddleShapes

@[expose] public section

/-! The beta inverse has an actual first principal-power correction,
not merely a prescribed residue. This is the input to the left
middle-head shape lemma. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower

variable {K : Type*} [Field K]

theorem half_linear_inverse_data (T : ValuationSubring K) (x a b B : T)
    (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (bv : (B:K)=1-alpha) (b0 : IsLocalRing.residue T B= -1)
    (jet : D.cofs.map (jetMap x 2)=
      cofactors (halfLinearCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b))) :
    ∃ I d : T, (I:K)=(1-alpha)⁻¹ ∧ I+1=x*d := by
  let ρ:=IsLocalRing.residue T
  let f:=jetMap x 2
  let q:=D.cofs
  obtain ⟨_z,_q0,_z0,live,_r3⟩:=half_linear_cofactor_data T x a b (1-alpha) D small na hp jet
  obtain ⟨_R,_rv,_nl,_nb,_n0,cross,_rr⟩:=D.second_residue_cofactor_ratios nx live
  have u20:=residue_ne_isUnit T (20:T) (by simpa [ρ,map_ofNat] using half_residue_twenty_ne hp)
  have u : IsUnit (20:JetRing x 2):=by simpa only [map_ofNat] using u20.map f
  have e:=half_linear_candidate_cofactors (f x) (f a) (f b) (jet_power_zero x 2) u
  dsimp only at e
  rw [←jet] at e
  have n0 : Near x 2 q.k0 (-x*q.k1):=by
    apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_neg,map_mul] using e.1
  have fit : B*q.k0=x*q.k1:=by
    apply Subtype.ext
    change (B:K)*(q.k0:K)=(x:K)*(q.k1:K)
    rw [bv]
    exact cross
  have nxT : x≠0:=by intro z;exact nx (by rw [z];rfl)
  have Bnear:=beta_plus_one_principal x B q.k0 q.k1 nxT (residue_ne_isUnit T q.k1 live) n0 fit
  have nb : ρ B≠0:=by rw [b0];exact neg_ne_zero.mpr one_ne_zero
  let I:=unitReciprocal T B nb
  have inv : I*B=1:=by
    apply Subtype.ext
    exact inv_mul_cancel₀ (coe_ne_zero_of_residue_ne T B nb)
  obtain ⟨d,hd⟩:=inverse_plus_one_principal x B I inv Bnear
  exact ⟨I,d,by rw [show (I:K)=(B:K)⁻¹ from coe_unitReciprocal T B nb,bv],hd⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
