module
public import SDIRKSevenAALeaderResidue
public import SDIRKSevenJointRingProgram
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section

section Map
variable {A B : Type*} [Arithmetic A] [Arithmetic B]

attribute [local simp] ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem wMinorNumerator_map (g : ProgramMap A B) (s z : A) :
    (g.f (wMinorNumerator s z).1,g.f (wMinorNumerator s z).2)=wMinorNumerator (g.f s) (g.f z) := by
  simp [wMinorNumerator,qValues,bareValues,wDen,wNum,wEdge]

end Map

variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic LeaderTopR := ringArith LeaderTopR
local instance : Arithmetic Nat := leaderScalar
local instance : Arithmetic LBase := leaderBaseOps
local instance : Arithmetic LTop := leaderTopOps
set_option linter.style.haveILetI false

omit [CharZero K] in
open RKResearch.Certified.CoefficientResultant in
theorem wMinorNumerator_field (s z : K) :
    @wMinorNumerator K (ringArith K) s z=(aaWDen s z,aaWNum s z) := by
  change @wMinorNumerator K (fieldOps K) s z=_
  letI : Arithmetic K := fieldOps K
  unfold wMinorNumerator
  rw [qValues_field,bareValues_field]
  simp only [wDen,wNum,wEdge,aaWDen,aaWNum,cubicFiberMinor,cubicFiberNumerator,
    cubicBezout,coeffWedge,subR,sub_eq_add_neg]
  rfl

theorem leader_Z_link (z s : K) (hz : aaQLeader z=0) (hs : aaProjectionF s z=0) :
    JointFraction (leaderEv z s hz hs) leaderRed z (leaderTopRead.f leaderZTopV) := by
  have h := JointFraction.point (leaderEv z s hz hs) leaderRed (baseToTop leaderZ)
  simpa only [leaderEv,leaderBaseEv_Z,MonicQuotient.ev_algebraMap,leaderRed,MonicTower.upperRed,
    MonicQuotient.red_algebraMap,MonicQuotient.red_root,leaderTopRead_Z] using h

theorem leader_S_link (z s : K) (hz : aaQLeader z=0) (hs : aaProjectionF s z=0)
    (h : leaderBaseCheck=true) : JointFraction (leaderEv z s hz hs) leaderRed s (leaderTopRead.f leaderSV) := by
  let ev := leaderEv z s hz hs
  let d := baseToTop leaderL
  have e : ev leaderY=ev d*s := by
    simp only [ev,d,leaderEv,MonicQuotient.ev_root,MonicQuotient.ev_algebraMap]
  have rr : leaderRed leaderY=leaderTopRead.f leaderYV := by
    simp only [leaderTopRead_Y,MonicTower.upperRed,MonicQuotient.red_root]
  have p := JointFraction.point ev leaderRed d
  have yp := JointFraction.point ev leaderRed leaderY
  have unit := leaderL_unit_pair h
  have nd := leaderUnitDetect z s hz hs d (isUnit_iff_exists_inv.mpr ⟨_,unit⟩)
  have di := JointFraction.invOf ev leaderRed p (leaderUnitDetect z s hz hs) unit
  have both := JointFraction.mul ev leaderRed yp di
  rw [e,rr,mul_right_comm _ s, mul_inv_cancel₀ nd,one_mul] at both
  have read : leaderTopRead.f leaderSV=leaderTopRead.f leaderYV*
      leaderTopRead.f (TowerVector.gConst leaderLiV) := leaderTopRead.mul _ _
  rw [read]
  exact both

section RawNormRing
variable {R : Type*} [CommRing R]
local instance : Arithmetic R := ringArith R

/-- The `pNorm` tape is a ring program; the semantic norm does not use
an inverse. Both quadratic-root orientations stay in the same algebra. -/
theorem norm_program_ring (s z w : R) : pNorm s z w=aaRawQuadraticNorm z (-w) s := by
  letI : Arithmetic (R×R) := pairOps s w
  letI : Arithmetic (QuadraticAlgebra R (-w) s) := ringArith _
  let g : ProgramMap (R×R) (QuadraticAlgebra R (-w) s) := by
    refine ⟨fun p=>⟨p.1,p.2⟩,?_,?_,?_,?_,?_⟩
    · intro n
      apply QuadraticAlgebra.ext
      · change (n:R)=((n:QuadraticAlgebra R (-w) s)).re
        simp
      · change (numR 0:R)=((n:QuadraticAlgebra R (-w) s)).im
        simp
    · intro x y; rfl
    · intro x y
      apply QuadraticAlgebra.ext
      · change x.1*y.1 + -(w*x.2*y.2)=x.1*y.1+(-w)*x.2*y.2
        ring
      · rfl
    · intro x; rfl
    · intro x
      apply QuadraticAlgebra.ext <;> change (numR 0:R)=0 <;> simp
  let d := @pRaw _ (pairOps s w) (z,numR 0) (numR 0,numR 1) (s,-numR 1)
  have e := pRaw_map g (z,numR 0) (numR 0,numR 1) (s,-numR 1)
  change (⟨d.1,d.2⟩:QuadraticAlgebra R (-w) s)=
    @pRaw _ (ringArith (QuadraticAlgebra R (-w) s)) ⟨z,numR 0⟩ ⟨numR 0,numR 1⟩ ⟨s,-numR 1⟩ at e
  simp only [native_num,Nat.cast_zero,Nat.cast_one,raw_program_ring] at e
  change (⟨d.1,d.2⟩:QuadraticAlgebra R (-w) s)=aaRawQuadratic z (-w) s at e
  have a : d.1=(aaRawQuadratic z (-w) s).re := congrArg QuadraticAlgebra.re e
  have b : d.2=(aaRawQuadratic z (-w) s).im := congrArg QuadraticAlgebra.im e
  change (d.1 ⇈ 2)+s*d.1*d.2+w*(d.2 ⇈ 2)=aaRawQuadraticNorm z (-w) s
  rw [native_pow,native_pow,a,b]
  unfold aaRawQuadraticNorm
  ring

end RawNormRing

/-- Generic preservation of the raw norm. Keep residue coordinates abstract
here so theorem elaboration need not normalize a finite certificate. -/
theorem joint_norm_link {A B F : Type*} [CommRing A] [CommRing B] [Field F]
    (ev : A→+*F) (red : A→+*B) {s z w : F} {rs rz rw : B}
    (hs : JointFraction ev red s rs) (hz : JointFraction ev red z rz)
    (hw : JointFraction ev red w rw) :
    JointFraction ev red (aaRawQuadraticNorm z (-w) s) (@pNorm B (ringArith B) rs rz rw) := by
  letI : Arithmetic F := ringArith F
  letI : Arithmetic B := ringArith B
  letI : Arithmetic (JointRead ev red) := jointOps ev red
  let S : JointRead ev red := ⟨s,rs,hs⟩
  let Z : JointRead ev red := ⟨z,rz,hz⟩
  let W : JointRead ev red := ⟨w,rw,hw⟩
  have linked (x : JointRead ev red) :
      JointFraction ev red ((exactProgram ev red).f x) ((residueProgram ev red).f x) := x.linked
  have h := linked (pNorm S Z W)
  have ez : (exactProgram ev red).f Z=z := rfl
  have es : (exactProgram ev red).f S=s := rfl
  have ew : (exactProgram ev red).f W=w := rfl
  have rz' : (residueProgram ev red).f Z=rz := rfl
  have rs' : (residueProgram ev red).f S=rs := rfl
  have rw' : (residueProgram ev red).f W=rw := rfl
  rw [pNorm_map (exactProgram ev red),pNorm_map (residueProgram ev red),ez,es,ew,rz',rs',rw',
    norm_program_ring] at h
  exact h

set_option maxHeartbeats 300000 in
/-- The cofactor and actual doubled Legendre norm are nonzero under the
potential degree drop. This is the literal whole-ring mod-13 residue proof. -/
theorem leader_gate_units_of_replay (replay : leaderAllPassed=true)
    (z s : K) (hz : aaQLeader z=0) (hs : aaProjectionF s z=0) :
    aaWDen s z≠0 ∧ aaRawQuadraticNorm z (-(aaWNum s z/aaWDen s z)) s≠0 := by
  have checks : (leaderBaseCheck=true ∧ leaderMinorCheck=true) ∧ leaderNormCheck=true := by
    simpa only [leaderAllPassed,Bool.and_eq_true] using replay
  let ev := leaderEv z s hz hs
  letI : Arithmetic (JointRead ev leaderRed) := jointOps ev leaderRed
  let S : JointRead ev leaderRed := ⟨s,leaderTopRead.f leaderSV,leader_S_link z s hz hs checks.1.1⟩
  let Z : JointRead ev leaderRed := ⟨z,leaderTopRead.f leaderZTopV,leader_Z_link z s hz hs⟩
  let pair := wMinorNumerator S Z
  have exacts : (pair.1.exact,pair.2.exact)=(aaWDen s z,aaWNum s z) := by
    have p := @wMinorNumerator_map _ K (jointOps ev leaderRed) (ringArith K) (exactProgram ev leaderRed) S Z
    change (pair.1.exact,pair.2.exact)=@wMinorNumerator K (ringArith K) s z at p
    exact p.trans (wMinorNumerator_field s z)
  have residues : (pair.1.residue,pair.2.residue)=(leaderTopRead.f leaderMnV.1,leaderTopRead.f leaderMnV.2) := by
    have p := wMinorNumerator_map (residueProgram ev leaderRed) S Z
    have q := wMinorNumerator_map leaderTopRead leaderSV leaderZTopV
    exact p.trans q.symm
  have m : JointFraction ev leaderRed (aaWDen s z) (leaderTopRead.f leaderMnV.1) := by
    have e : pair.1.exact=aaWDen s z := congrArg Prod.fst exacts
    have r : pair.1.residue=leaderTopRead.f leaderMnV.1 := congrArg Prod.fst residues
    have p := pair.1.linked
    rwa [e,r] at p
  have n : JointFraction ev leaderRed (aaWNum s z) (leaderTopRead.f leaderMnV.2) := by
    have e : pair.2.exact=aaWNum s z := congrArg Prod.snd exacts
    have r : pair.2.residue=leaderTopRead.f leaderMnV.2 := congrArg Prod.snd residues
    have p := pair.2.linked
    rwa [e,r] at p
  have mProd := leaderTopInverse_exact leaderMnV.1 leaderMiV checks.1.2
  have neM := JointFraction.nonzero ev leaderRed m (leaderUnitDetect z s hz hs)
    (isUnit_iff_exists_inv.mpr ⟨_,mProd⟩)
  have w := JointFraction.mul ev leaderRed n (JointFraction.invOf ev leaderRed m (leaderUnitDetect z s hz hs) mProd)
  have wread : leaderTopRead.f leaderWV=leaderTopRead.f leaderMnV.2*leaderTopRead.f leaderMiV :=
    leaderTopRead.mul leaderMnV.2 leaderMiV
  have W : JointFraction ev leaderRed (aaWNum s z/aaWDen s z) (leaderTopRead.f leaderWV) := by
    rw [div_eq_mul_inv,wread]; exact w
  have nr : leaderTopRead.f leaderNormV=
      pNorm (leaderTopRead.f leaderSV) (leaderTopRead.f leaderZTopV) (leaderTopRead.f leaderWV) :=
    pNorm_map leaderTopRead leaderSV leaderZTopV leaderWV
  have normProd := leaderTopInverse_exact leaderNormV leaderNiV checks.2
  refine ⟨neM,?_⟩
  have link := joint_norm_link ev leaderRed S.linked Z.linked W
  rw [←nr] at link
  exact JointFraction.nonzero ev leaderRed link (leaderUnitDetect z s hz hs)
    (isUnit_iff_exists_inv.mpr ⟨_,normProd⟩)

/-- Excludes the cubic degree drop from genuine point equations. No nonzero
minor or exact-field reduction is an input, and only the two small Boolean
premises encode the primary and rank-54 arithmetic. -/
theorem aa_leader_ne_of_literal_replays (primary : primaryCoeffPassed=true) (leader : leaderAllPassed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) : aaQLeader z≠0 := by
  intro hq
  have hF := actual_AA_primary_horizon_of_literal_coefficients primary point
  have units := leader_gate_units_of_replay leader z (u+v) hq hF
  have W : u*v=aaWNum (u+v) z/aaWDen (u+v) z := by
    apply (eq_div_iff units.1).mpr
    rw [mul_comm (u*v)]
    exact aa_w_product_numerator point
  have hD := aa_raw_norm_zero_of_contact point.D
  rw [W] at hD
  exact units.2 hD

theorem actual_guarded_AA_leader_ne_of_literal_replays
    (primary : primaryCoeffPassed=true) (leader : leaderAllPassed=true)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : aaQLeader γ⁻¹≠0 := by
  obtain ⟨point,_⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2
  exact aa_leader_ne_of_literal_replays primary leader point

/-- The honest native alternative is now sharpened without another H receipt. -/
theorem aa_secondary_exact_of_spectral_read (primary : primaryCoeffPassed=true) (leader : leaderAllPassed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) (hs : AAGenericSpectralRead z u v) :
    aaProjectionH z (u+v)=0 := hs.second.resolve_left (aa_leader_ne_of_literal_replays primary leader point)

#print axioms leader_gate_units_of_replay
#print axioms aa_leader_ne_of_literal_replays
#print axioms actual_guarded_AA_leader_ne_of_literal_replays
#print axioms aa_secondary_exact_of_spectral_read

end
end RKResearch.Certified.MixedResidue.AAFour
end
