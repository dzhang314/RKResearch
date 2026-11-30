module
public import SDIRKSevenAAZWResidueModel
public import SDIRKSevenAAStripExact

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch Module Polynomial
open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.FiniteFreeResidueLift
open scoped Matrix

noncomputable section
set_option linter.style.haveILetI false
local instance : Fact (1<(101:Nat)) := ⟨by decide⟩

/-- The established scalar arithmetic remains explicit and disjoint
from the new Z/W arithmetic packet. -/
structure AAJointSReplays : Prop where
  primary : primaryCoeffPassed=true
  four : fourPassed=true
  secD : secondaryCoeffPassed=true
  secH : secondaryHPassed=true
  leader : leaderAllPassed=true
  strip0 : hensel0Passed=true
  strip1 : hensel1Passed=true
  strip3 : hensel3Passed=true
  strip4 : hensel4Passed=true
  modSmall : res101Passed0=true
  modMedium : res101Passed1=true
  modWide : res101WidePassed=true
  sample : spectral101SamplePassed=true

variable {K : Type} [Field K] [CharZero K]

private theorem q_nontrivial {R : Type*} [CommRing R] [Nontrivial R] {q : R[X]} {n : ℕ}
    (m : q.Monic) (d : q.natDegree=n) (h : 0<n) : Nontrivial (MonicQuotient.Q q) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h
  exact (MonicQuotient.basis m d).equivFun.symm.injective.nontrivial

omit [CharZero K] in
private theorem aaFColumn_link {A B : Type} [CommRing A] [CommRing B]
    (e : A→+*K) (r : A→+*B) {s : K} {sr : B}
    (lnk : JointFraction e r s sr) (i : Fin 31) :
    JointFraction e r (aaFColumn s i) (aaFColumn sr i) := by
  let c : JointFraction e r (0:K) (0:B) := by simpa using JointFraction.integer e r 0
  exact jointFraction_natural₃ (fun s _ _=>aaFColumn s i) e r
    (fun f s _ _=>aaFColumn_map f s i) s 0 0 sr 0 0 lnk c c

omit [CharZero K] in
private theorem aaQColumn_link {A B : Type} [CommRing A] [CommRing B]
    (e : A→+*K) (r : A→+*B) {z s : K} {zr sr : B}
    (lz : JointFraction e r z zr) (ls : JointFraction e r s sr) (i : Fin 4) :
    JointFraction e r (aaQColumn z s i) (aaQColumn zr sr i) := by
  let c : JointFraction e r (0:K) (0:B) := by simpa using JointFraction.integer e r 0
  exact jointFraction_natural₃ (fun z s _=>aaQColumn z s i) e r
    (fun f z s _=>aaQColumn_map f z s i) z s 0 zr sr 0 lz ls c

/-- The exact finite-free tower has dimensions 1757, 30, 3 over its
successive bases. No lead is assumed nonzero on an actual field point,
and the exact clock values need not themselves be integral. -/
theorem aa_fail_of_ZW_receipts (cert : AAResidueZWReceipts) (scale : Spectral101Scale)
    (z s w : K) (s0 : aaJointQuotient.eval₂ (Int.castRingHom K) s=0)
    (z0 : (finitePolynomial (aaFColumn s)).eval z=0)
    (w0 : (finitePolynomial (aaQColumn z s)).eval w=0)
    (h0 : aaProjectionH z s=0) (k0 : aaCubicNormUnit z s w=0) : False := by
  let eS := spectral101Ev s s0
  let rS := spectral101Red scale
  let ls : JointFraction eS rS s aaResSRoot := spectral101_sum_link scale s s0
  let zs := FractionalRootStage.of_coefficients eS rS z (aaFColumn s) aaResFCoeffs
    cert.fInv cert.fLeader (aaFColumn_link eS rS ls) z0
  let eZ := zs.exactMap (by decide : 0<30)
  let rZ := zs.residueMap (by decide : 0<30)
  let lz : JointFraction eZ rZ z (aaResZRoot cert.fInv) := zs.root_link (by decide)
  let lsZ : JointFraction eZ rZ s (aaResZS cert.fInv) := zs.old_link (by decide) ls
  let ws := FractionalRootStage.of_coefficients eZ rZ w (aaQColumn z s) (aaResQCoeffs cert.fInv)
    cert.qInv cert.qLeader (aaQColumn_link eZ rZ lz lsZ) w0
  let eW := ws.exactMap (by decide : 0<3)
  let rW := ws.residueMap (by decide : 0<3)
  let lzW : JointFraction eW rW z (aaResWZ cert.qInv) := ws.old_link (by decide) lz
  let lsW : JointFraction eW rW s (aaResWS cert.qInv) := ws.old_link (by decide) lsZ
  let lw : JointFraction eW rW w (aaResWRoot cert.qInv) := ws.root_link (by decide)
  -- Literal dimensions and nontriviality come from the monic relations.
  let S_m := scaledMonicRoot_monic aaJointQuotient 1757
  let S_d := scaledMonicRoot_degree aaJointQuotient 1757
  letI : Nontrivial Spectral101Integral := q_nontrivial S_m S_d (by decide)
  letI : Nontrivial AAResS := q_nontrivial spectral101Polynomial_monic spectral101Polynomial_degree (by decide)
  let zM := finiteMonic_monic aaResFCoeffs cert.fInv cert.fLeader
  let zD := finiteMonic_degree aaResFCoeffs cert.fInv cert.fLeader
  letI : Nontrivial (AAResZ cert.fInv) := q_nontrivial zM zD (by decide)
  letI : Nontrivial zs.Exact :=
    q_nontrivial (scaledMonicRoot_monic zs.integral 30) (scaledMonicRoot_degree zs.integral 30) (by decide)
  let wM := finiteMonic_monic (aaResQCoeffs cert.fInv) cert.qInv cert.qLeader
  let wD := finiteMonic_degree (aaResQCoeffs cert.fInv) cert.qInv cert.qLeader
  -- Compose the two local compatible bases with the existing S basis.
  let bS := MonicQuotient.basis S_m S_d
  let cS := (MonicQuotient.basis spectral101Polynomial_monic spectral101Polynomial_degree).isUnitSMul
    (w:=fun i : Fin 1757=>(ZTo101 spectral101Lead)^i.val) (fun i=>(mod101_unit_of_ne_zero scale.nz).pow i.val)
  have coS : Compatible ZTo101 rS bS cS :=
    scaledBasis_compatible ZTo101 aaJointQuotient spectral101Polynomial 1757 (by decide)
      aaJointQuotient_degree_le spectral101Polynomial_monic spectral101Polynomial_degree
      (mod101_unit_of_ne_zero scale.nz) scale.normalized
  have rs (a : ℤ) : rS (algebraMap ℤ Spectral101Integral a)=algebraMap Mod101 AAResS (ZTo101 a) :=
    MonicQuotient.ev_algebraMap _ _ _ _ _
  let bZ := zs.exactBasis
  let cZ := zs.residueBasis zM zD
  let bW := ws.exactBasis
  let cW := ws.residueBasis wM wD
  have cz : Compatible rS rZ bZ cZ := zs.compatible (by decide) zM zD
  have cw : Compatible rZ rW bW cW := ws.compatible (by decide) wM wD
  have sz : Compatible ZTo101 rZ (bS.smulTower bZ) (cS.smulTower cZ) :=
    compatible_smulTower ZTo101 rS rZ bS cS bZ cZ rs (zs.residueMap_scalar (by decide)) coS cz
  have rz (a : ℤ) : rZ (algebraMap ℤ zs.Exact a)=algebraMap Mod101 (AAResZ cert.fInv) (ZTo101 a) := by
    rw [IsScalarTower.algebraMap_apply ℤ Spectral101Integral zs.Exact, zs.residueMap_scalar,rs,
      IsScalarTower.algebraMap_apply Mod101 AAResS (AAResZ cert.fInv)]
  have sw : Compatible ZTo101 rW ((bS.smulTower bZ).smulTower bW) ((cS.smulTower cZ).smulTower cW) :=
    compatible_smulTower ZTo101 rZ rW (bS.smulTower bZ) (cS.smulTower cZ) bW cW
      rz (ws.residueMap_scalar (by decide)) sz cw
  have se (a : ℤ) : eW (algebraMap ℤ ws.Exact a)=(Int.castRingHom K) a := by
    rw [IsScalarTower.algebraMap_apply ℤ zs.Exact ws.Exact,ws.exactMap_scalar,
      IsScalarTower.algebraMap_apply ℤ Spectral101Integral zs.Exact,zs.exactMap_scalar]
    exact MonicQuotient.ev_algebraMap _ _ _ _ _
  apply no_common_zero_of_jointFraction_span_top ZTo101 rW (Int.castRingHom K) eW
    ((bS.smulTower bZ).smulTower bW) ((cS.smulTower cZ).smulTower cW)
    ZMod.intCast_surjective sw se Int.cast_injective
    (aaCubicNormGenerators (aaResWZ cert.qInv) (aaResWS cert.qInv) (aaResWRoot cert.qInv)) cert.unitIdeal
  intro i
  have q := jointFraction_natural₃ (fun x y z=>aaCubicNormGenerators x y z i) eW rW
    (fun f x y z=>aaCubicNormGenerators_map f x y z i) z s w _ _ _ lzW lsW lw
  have zero : aaCubicNormGenerators z s w i=0 := by
    unfold aaCubicNormGenerators
    split_ifs
    · exact h0
    · exact k0
  rw [zero] at q
  exact q

/-- Actual ordinary order enters at the tableau. Apart from already
separate S arithmetic, only the concrete residue receipts remain. -/
theorem actual_guarded_AA_no_order_of_ZW_receipts (base : AAJointSReplays) (cert : AAResidueZWReceipts)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  obtain ⟨point,rows⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2
  have p : AAAlgebraicPoint z u v := point
  have f0 := actual_AA_primary_horizon_of_literal_coefficients base.primary p
  have small := actual_scalar_AA_four_sums_of_literal_replay base.four p
  have d0 := actual_AA_secondaryD_zero_of_literal_coefficients base.secD p
  have hh := aa_actual_H_or_leader_zero_of_literal_receipts base.secD base.secH p
  have h0 := hh.resolve_left (aa_leader_ne_of_literal_replays base.primary base.leader p)
  have k0 := aaCubicNormUnit_zero p h0 d0 rows
  have s0 := aa_actual_joint_quotient_of_jet_replays base.primary base.leader
    base.strip0 base.strip1 base.strip3 base.strip4 p ⟨f0,small,hh,d0⟩
  have scale := spectral101Scale_of_replays
    (aa_joint_strip_dvd_of_jet_replays base.strip0 base.strip1 base.strip3 base.strip4)
    base.modSmall base.modMedium base.modWide base.sample
  apply aa_fail_of_ZW_receipts cert scale z (u+v) (u*v) s0 _ (aaQColumn_zero p) h0 k0
  rw [aaFColumn_eval]
  exact f0

#print axioms aa_fail_of_ZW_receipts
#print axioms actual_guarded_AA_no_order_of_ZW_receipts

end
end RKResearch.Certified.MixedResidue.AAFour
end
