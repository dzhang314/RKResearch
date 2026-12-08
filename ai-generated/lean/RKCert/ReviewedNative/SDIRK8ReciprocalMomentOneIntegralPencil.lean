module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneNonlinearRatios
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentDecomposedPencil

@[expose] public section

/-! Exact normalized supported pencil on the one center, for either
cofactor branch. The left alternative is supplied with its verified
field scale; the stable right base multiple is removed in all reads. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem one_integral_pencil (T : ValuationSubring K) (x a b V W Q t R : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (center : IsLocalRing.residue T V=1)
    (n1 : (V:K)-1≠0) (n2 : (V:K)-2≠0)
    (wval : (W:K)=oneW (x:K) (V:K)) (qval : (Q:K)=oneQ (x:K) (V:K)) (relation : Q=W^2*t)
    (h : D.h=oneHead W Q) (rh : D.rh=oneRhat Q) (rz : D.rz=oneRz W Q t)
    (lam : D.lam=oneLam (x:K) (W:K) (Q:K) delta) (nu : D.nu=oneNu (W:K) delta)
    (ratio : D.lam*(R:K)=D.nu) (nlam : D.lam≠0)
    (l1 : Head4 T) (k : K)
    (left : l1.map T.subtype=scaleHead k (leftShift alpha (frontHead (x:K) (a:K) (b:K)))) :
    ∃ P : IntegralPencil T x c4 c5 edge,
      P.l0=positiveBase x (frontHead x a b) ∧ P.l1=l1 ∧
      P.r0=positiveBase x D.h ∧ P.r1=Head4.comb 1 D.rh R D.rz := by
  let ρ:=IsLocalRing.residue T
  have nvbar : ρ V≠0:=by rw [show ρ V=1 from center];exact one_ne_zero
  have ncbar : ρ (2*V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have nv : (V:K)≠0:=coe_ne_zero_of_residue_ne T V nvbar
  have nc : 2*(V:K)-1≠0:=coe_ne_zero_of_residue_ne T (2*V-1) ncbar
  obtain ⟨_np0,np1,_A,_B,_D⟩:=rear_ratios_cancelled (V:K) nv n1 nc n2
  have hm : D.h.map T.subtype=oneHead (W:K) (Q:K):=by
    rw [h]
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneHead]
  have rm : D.rh.map T.subtype=oneRhat (Q:K):=by
    rw [rh]
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRhat]
    exact Or.inl rfl
  have zm : D.rz.map T.subtype=oneRz (W:K) (Q:K) (t:K):=by
    rw [rz]
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRz]
    exact Or.inl (Or.inl (Or.inl rfl))
  have p:=family ((x:K)*headP1 (V:K))⁻¹
  rw [normalize_one_head (x:K) (V:K) nx np1,←wval,←qval,←hm] at p
  have scaled:=realized_scale_right_second p (oneDen (x:K) (W:K))
  have rel : (Q:K)=(W:K)^2*(t:K):=congrArg Subtype.val relation
  have decomp:=one_shift_scaled (x:K) (W:K) (Q:K) (t:K) delta rel
  rw [←hm,←rm,←zm,←lam,←nu] at decomp
  exact integral_pencil_of_decomposed_right T x a b R D.h D.rh D.rz l1
    c4 c5 edge alpha D.lam D.nu (oneGamma (W:K) delta) k _ scaled decomp ratio nlam left

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
