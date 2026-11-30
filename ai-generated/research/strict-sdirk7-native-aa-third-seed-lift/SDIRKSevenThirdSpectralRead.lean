module
public import SDIRKSevenThirdSpectralData
public import SDIRKSevenAAPrimaryIdentity
public import SDIRKSevenThirdExceptional
public import SDIRKSevenHermiteContacts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Read the actual finite-degree column in the two remaining variables,
not a sample value at a selected arithmetic root. -/
def thirdRead (z u : K) (a : Fin 4→BivCoeff) : Fin 4→K :=
  fun j=>coeffBiv z u (a j)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem thirdQ_read (z u v : K) :
    evalCoeffs (thirdRead z u thirdQTerms) v=
      5040*causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v) := by
  rw [evalCoeffs_cubic]
  norm_num [thirdRead,thirdQTerms,coeffBivMap_apply,coeffEval,causalQ,
      arithmeticCoeffs,causalAdvance,betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem thirdBare4_read (z u v : K) :
    evalCoeffs (thirdRead z u thirdBare4Terms) v=4*reducedCubic z u v := by
  rw [evalCoeffs_cubic]
  norm_num [thirdRead,thirdBare4Terms,coeffBivMap_apply,coeffEval,
    reducedCubic,strippedArithmetic,hermiteGram]
  ring

set_option maxHeartbeats 2500000 in
theorem thirdRank2_read (z u v : K) :
    evalCoeffs (thirdRead z u thirdRank2Terms) v=2*thirdSeedRankRatio z u v := by
  rw [evalCoeffs_cubic]
  norm_num [thirdRead,thirdRank2Terms,coeffBivMap_apply,coeffEval,
    thirdSeedRankRatio,arithmeticH,arithmeticKappa]
  ring

omit [CharZero K] in
theorem thirdCubic_read (z u v : K) :
    evalCoeffs (thirdRead z u thirdCubicTerms) v=thirdSeedCubic v := by
  rw [evalCoeffs_cubic]
  norm_num [thirdRead,thirdCubicTerms,coeffBivMap_apply,coeffEval,thirdSeedCubic]
  ring

set_option linter.style.haveILetI false in
/-- Sound exact direct-v projection, using one Boolean that checks
every integer coefficient of the entire determinant polynomial. -/
theorem thirdPrimary_identity (paid : thirdPrimaryPassed=true) (z u : K) :
    cubicBezoutDet (thirdRead z u thirdQTerms) (thirdRead z u thirdBare4Terms)=
      (thirdFScale:K)*z^4*coeffBiv z u thirdFTerms := by
  letI : Arithmetic BivCoeff := bivArith
  letI : Arithmetic K := ringArith K
  let g := coeffBivMap z u
  have h := coeffBivMap_zero z u thirdPrimaryDiff paid
  change g.f (primaryDet thirdQTerms thirdBare4Terms ⊖ numR thirdFScale*primaryZ4*thirdFTerms)=0 at h
  rw [g.sub,g.mul,g.mul,g.num,primaryDet_map] at h
  have eqQ : (fun i=>g.f (thirdQTerms i))=thirdRead z u thirdQTerms := rfl
  have eqP : (fun i=>g.f (thirdBare4Terms i))=thirdRead z u thirdBare4Terms := rfl
  rw [eqQ,eqP,primaryDet_ring] at h
  rw [show g.f primaryZ4=z^4 from primaryZ4_read z u,
    show g.f thirdFTerms=coeffBiv z u thirdFTerms from rfl] at h
  apply sub_eq_zero.mp
  have c : ((Int.ofNat thirdFScale : Int):K)=(thirdFScale:K) := by simp
  simpa only [subR,sub_eq_add_neg,numR,c] using h

structure AAThirdSpectralContact (z u : K) : Prop where
  first : thirdSeedCubic u=0
  horizon : coeffBiv z u thirdFTerms=0
  det : cubicBezoutDet (thirdRead z u thirdQTerms) (thirdRead z u thirdRank2Terms)=0 ∨
    cubicBezoutDet (thirdRead z u thirdQTerms) (thirdRead z u thirdCubicTerms)=0

/-- The arithmetic check consumes an entire signed coefficient table.
The other projections remain nominal cubic determinants at any root. -/
theorem third_spectral_of_actual_contact (paid : thirdPrimaryPassed=true)
    (z u v : K) (zn : z≠0) (vn : v≠0) (h : AAMissingThirdContact z u v)
    (p : causalP z (arithmeticCoeffs u) (arithmeticCoeffs v)=0) :
    AAThirdSpectralContact z u := by
  obtain ⟨un,_,_⟩ := third_seed_cubic_spacings h.firstCubic
  obtain ⟨u1,u2,v1,v2⟩ := h.avoids_one_two
  have b := reduced_cubic_of_QP zn un u1 u2 vn v1 v2 h.q p
  have qq : evalCoeffs (thirdRead z u thirdQTerms) v=0 := by
    rw [thirdQ_read,h.q,mul_zero]
  have bb : evalCoeffs (thirdRead z u thirdBare4Terms) v=0 := by
    rw [thirdBare4_read,b,mul_zero]
  have r := cubicBezoutDet_eq_zero_of_common_root _ _ _ qq bb
  rw [thirdPrimary_identity paid] at r
  have fn : (thirdFScale:K)≠0 := by norm_num [thirdFScale]
  have f := (mul_eq_zero.mp r).resolve_left (mul_ne_zero fn (pow_ne_zero 4 zn))
  refine ⟨h.firstCubic,f,?_⟩
  rcases h.either with g|k
  · left
    exact cubicBezoutDet_eq_zero_of_common_root _ _ v qq (by rw [thirdRank2_read,g,mul_zero])
  · right
    exact cubicBezoutDet_eq_zero_of_common_root _ _ v qq (by rw [thirdCubic_read,k])

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- The only finite input to this actual projection is the exact
integer table identity. Both the missing-seed orientation and the
exceptional-stride guards are concluded from the original method. -/
theorem actual_AA_missing_third_spectral_contacts (paid : thirdPrimaryPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    (seed z A 2=0 → AAThirdSpectralContact z u) ∧
      (seed z A 5=0 → AAThirdSpectralContact z v) := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  change (seed z A 2=0 → AAThirdSpectralContact z u) ∧
    (seed z A 5=0 → AAThirdSpectralContact z v)
  have cs := actual_AA_missing_third_contacts ho ha hd hγ hb hf hr
  have p := (actual_causal_QP ho ha hd hγ true true hf ⟨hb 5,hr⟩).2
  change causalP z (causalPhaseCoeffs u true) (causalPhaseCoeffs v true)=0 at p
  simp only [A_causal_coeffs] at p
  have prv := (causalP_swap z (arithmeticCoeffs u) (arithmeticCoeffs v)).trans p
  have un : u≠0 := (actual_front_local_reads ho ha hd hγ).first_ne
  have vn : v≠0 := (actual_rear_local_reads ho ha hd hγ (hb 5)).first_ne
  exact ⟨fun e=>third_spectral_of_actual_contact paid z u v (inv_ne_zero hγ) vn (cs.1 e) p,
    fun e=>third_spectral_of_actual_contact paid z v u (inv_ne_zero hγ) un (cs.2 e) prv⟩

#print axioms thirdPrimary_identity
#print axioms actual_AA_missing_third_spectral_contacts

end
end RKResearch.Certified.MixedResidue.AAFour
end
