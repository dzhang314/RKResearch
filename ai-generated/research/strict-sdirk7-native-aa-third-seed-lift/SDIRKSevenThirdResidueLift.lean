module
public import SDIRKSevenThirdResidueSound
public import SDIRKSevenAAFractionalNormIngress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.FiniteFreeResidueLift
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open TowerVector
open Polynomial
open scoped Matrix

noncomputable section
set_option linter.style.haveILetI false
local instance : Fact (1<(149:Nat)) := ⟨by decide⟩
local instance : Arithmetic Nat := mod149Scalar
local instance : Arithmetic Mod149 := ringArith Mod149
local instance : Arithmetic ThirdUV := thirdUOps
local instance : Arithmetic ThirdURing := ringArith ThirdURing


variable {K : Type} [Field K] [CharZero K]

private theorem q_nontrivial {R : Type*} [CommRing R] [Nontrivial R]
    {q : R[X]} {n : ℕ} (m : q.Monic) (d : q.natDegree=n) (h : 0<n) :
    Nontrivial (MonicQuotient.Q q) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h
  exact (MonicQuotient.basis m d).equivFun.symm.injective.nontrivial

private theorem thirdCoeff_map {R T : Type*} [CommRing R] [CommRing T]
    (f : R→+*T) (z u : R) (a : BivCoeff) :
    f (coeffBiv z u a)=coeffBiv (f z) (f u) a := by
  simp only [coeffBivMap_apply]
  change f (ure (ure (fun c:Int=>(c:R)) z) u a)=
    ure (ure (fun c:Int=>(c:T)) (f z)) (f u) a
  simp_rw [ure_map_hom,map_intCast]

theorem thirdDet_map {R T : Type*} [CommRing R] [CommRing T]
    (h : R→+*T) (z u : R) (t : Fin 4→BivCoeff) :
    h (thirdDet z u t)=thirdDet (h z) (h u) t := by
  unfold thirdDet cubicBezoutDet
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply,Matrix.map_apply,cubicBezout,coeffWedge,thirdCoeff_map]

omit [CharZero K] in
private theorem thirdCol_link {A B : Type} [CommRing A] [CommRing B]
    (e : A→+*K) (r : A→+*B) {u : K} {ur : B}
    (lnk : JointFraction e r u ur) (j : Fin 31) :
    JointFraction e r (thirdFCol u j) (thirdFCol ur j) := by
  let c : JointFraction e r (0:K) (0:B) := by simpa using JointFraction.integer e r 0
  exact jointFraction_natural₃ (fun u _ _=>thirdFCol u j) e r
    (fun f u _ _=>thirdFCol_map f u j) u 0 0 ur 0 0 lnk c c

omit [CharZero K] in
private theorem thirdDet_link {A B : Type} [CommRing A] [CommRing B]
    (e : A→+*K) (r : A→+*B) {z u : K} {zr ur : B}
    (lz : JointFraction e r z zr) (lu : JointFraction e r u ur)
    (t : Fin 4→BivCoeff) :
    JointFraction e r (thirdDet z u t) (thirdDet zr ur t) := by
  let c : JointFraction e r (0:K) (0:B) := by simpa using JointFraction.integer e r 0
  exact jointFraction_natural₃ (fun z u _=>thirdDet z u t) e r
    (fun f z u _=>thirdDet_map f z u t) z u 0 zr ur 0 lz lu c

set_option maxHeartbeats 3000000 in
/-- Transfer out of the entire scaled (3,30) tower, not out of
the finite rational points. The earlier finite tests are explicit. -/
theorem no_AAThirdSpectralContact_of_residue (cert : AAThirdResidueFacts)
    (z u : K) (h : AAThirdSpectralContact z u) : False := by
  let f := Int.castRingHom K
  let r := Int.castRingHom Mod149
  let uh := fun i : Fin 4 => (thirdHInt i : K)
  let bh := fun i : Fin 4 => thirdModRead.f (thirdHNat i)
  have h0 : (finitePolynomial uh).eval u=0 := by
    rw [←eval₂_id,finitePolynomial_eval₂]
    change evalCoeffs uh u=0
    rw [evalCoeffs_cubic]
    have e := h.first
    unfold thirdSeedCubic at e
    norm_num [uh,thirdHInt]
    linear_combination e
  have uLead : thirdModRead.f thirdHInv*bh (Fin.last 3)=1 := by decide
  have lk (i : Fin 4) : JointFraction f r (uh i) (bh i) := by
    have rcast : bh i=(thirdHInt i:Mod149) := by
      fin_cases i <;> decide
    rw [rcast]
    exact JointFraction.integer f r (thirdHInt i)
  let us := FractionalRootStage.of_coefficients f r u uh bh
    (thirdModRead.f thirdHInv) uLead lk h0
  let eu := us.exactMap (by decide : 0<3)
  let ru := us.residueMap (by decide : 0<3)
  have lu : JointFraction eu ru u thirdURoot := us.root_link (by decide)
  let bz := fun i : Fin 31=>thirdURead.f (thirdFColV i)
  have zLead : thirdFInv*bz (Fin.last 30)=1 := by
    change thirdFInv*thirdURead.f (thirdFColV (Fin.last 30))=1
    rw [thirdFColV_read]; exact cert.lead
  have hz0 : (finitePolynomial (thirdFCol u)).eval z=0 := by
    rw [thirdFCol_eval]
    exact h.horizon
  have zlk (i : Fin 31) : JointFraction eu ru (thirdFCol u i) (bz i) := by
    change JointFraction eu ru (thirdFCol u i) (thirdURead.f (thirdFColV i))
    rw [thirdFColV_read]
    exact thirdCol_link eu ru lu i
  let zs := FractionalRootStage.of_coefficients eu ru z (thirdFCol u) bz
    thirdFInv zLead zlk hz0
  let ez := zs.exactMap (by decide : 0<30)
  let rz := zs.residueMap (by decide : 0<30)
  have lz : JointFraction ez rz z thirdZRoot := zs.root_link (by decide)
  have lul : JointFraction ez rz u thirdUZ := zs.old_link (by decide) lu
  have um := finiteMonic_monic bh (thirdModRead.f thirdHInv) uLead
  have ud := finiteMonic_degree bh (thirdModRead.f thirdHInv) uLead
  have zm := finiteMonic_monic bz thirdFInv zLead
  letI : Nontrivial ThirdURing := q_nontrivial um ud (by decide)
  have zd := finiteMonic_degree bz thirdFInv zLead
  letI : Nontrivial us.Exact :=
    q_nontrivial (scaledMonicRoot_monic us.integral 3) (scaledMonicRoot_degree us.integral 3) (by decide)
  let bu := us.exactBasis
  let cu := us.residueBasis um ud
  let bZ := zs.exactBasis
  let cZ := zs.residueBasis zm zd
  have coU : Compatible r ru bu cu := us.compatible (by decide) um ud
  have coZ : Compatible ru rz bZ cZ := zs.compatible (by decide) zm zd
  have scR (k : ℤ) : ru (algebraMap ℤ us.Exact k)=algebraMap Mod149 ThirdURing (r k) :=
    us.residueMap_scalar (by decide) k
  have co : Compatible r rz (bu.smulTower bZ) (cu.smulTower cZ) :=
    compatible_smulTower r ru rz bu cu bZ cZ scR (zs.residueMap_scalar (by decide)) coU coZ
  have sc (k : ℤ) : ez (algebraMap ℤ zs.Exact k)=f k := by
    rw [IsScalarTower.algebraMap_apply ℤ us.Exact zs.Exact,zs.exactMap_scalar,us.exactMap_scalar]
  have one (t : Fin 4→BivCoeff) (unit : IsUnit (thirdDet thirdZRoot thirdUZ t))
      (eq : thirdDet z u t=0) : False := by
    let v := thirdDet thirdZRoot thirdUZ t
    have im : Set.range (fun _ : Unit=>v)={v} := by ext x; simp
    have top : Ideal.span (Set.range (fun _ : Unit=>v))=⊤ := by
      rw [im,Ideal.span_singleton_eq_top]
      exact unit
    apply no_common_zero_of_jointFraction_span_top r rz f ez (bu.smulTower bZ)
      (cu.smulTower cZ) ZMod.intCast_surjective co sc Int.cast_injective _ top
    intro _
    have p := thirdDet_link ez rz lz lul t
    rw [eq] at p
    exact p
  rcases h.det with a|b
  · exact one thirdRank2Terms cert.ratio a
  · exact one thirdCubicTerms cert.double b

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem actual_all_live_AA_third_seed_guards (p : thirdPrimaryPassed=true)
    (r : thirdResiduePassed=true) (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    seed γ⁻¹ A 2≠0 ∧ seed γ⁻¹ A 5≠0 := by
  have cert := thirdResidue_sound r
  have c := actual_AA_missing_third_spectral_contacts p ho ha hd hγ hb hf hr
  exact ⟨fun e=>no_AAThirdSpectralContact_of_residue cert _ _ (c.1 e),
    fun e=>no_AAThirdSpectralContact_of_residue cert _ _ (c.2 e)⟩

#print axioms no_AAThirdSpectralContact_of_residue
#print axioms actual_all_live_AA_third_seed_guards

end
end RKResearch.Certified.MixedResidue.AAFour
end
