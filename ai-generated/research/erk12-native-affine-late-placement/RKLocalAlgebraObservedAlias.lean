module

public import RKProfileMultiplierSplit

@[expose] public section

/-! # Closed local features are copied by any observing coordinate sample -/
namespace RKResearch.Certified.Graded

open Reverse
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

/-- Let the displayed original coordinates detect every column of X,
and suppose a physical feature is stable under its indicator. If that
feature's local true columns form a unital pointwise algebra, the read
at a named stage is literally the read at some sampled stage. No
coordinate order, phase cardinality, or rank hypothesis is required. -/
theorem local_algebra_profile_matches_sample {F X : Submodule K (Fin n → K)}
    (sample : Fin m → Fin n) (one : (1 : Fin n → K)∈X)
    (observes : ∀ u∈X, (∀ k, u (sample k)=0) → u=0)
    (t : Fin n) (mask : ∀ u∈X, profileIndicator F t*u∈X)
    (closed : let W := profileColumns F X (profileSiteOf F t)
      ∀ u∈W, ∀ v∈W, u*v∈W) :
    ∃ k, ProfileEq X t (sample k) := by
  classical
  let x := profileSiteOf F t
  let T := ProfileFibre F x
  let q : T := ⟨t,rfl⟩
  let R := profileRestrict F x
  let W := profileColumns F X x
  have restrict (v : Fin n → K) (j : T) : R v j=v j.val := rfl
  have oneW : (1 : T → K)∈W := by
    change (1 : T → K)∈X.map R
    exact ⟨1,one,rfl⟩
  by_contra none
  have pick (k : Fin m) :
      ∃ v∈W, v q=1 ∧ ∀ j : T, j.val=sample k → v j=0 := by
    by_cases can : profileSiteOf F (sample k)=x
    · have separated : ∃ u∈X, u t≠u (sample k) := by
        by_contra! h
        exact none ⟨k,h⟩
      obtain ⟨u,hu,ne⟩ := separated
      let a := u t-u (sample k)
      let z : Fin n → K := a⁻¹ • (u-u (sample k) • (1 : Fin n → K))
      have nz : a≠0 := sub_ne_zero.mpr ne
      have zin : z∈X := X.smul_mem _ (X.sub_mem hu (X.smul_mem _ one))
      refine ⟨R z,Submodule.mem_map_of_mem zin,?_ ,?_⟩
      · simp only [restrict,q,z,a,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,
          mul_one,inv_mul_cancel₀ nz]
      · intro j e
        simp only [restrict,z,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,mul_one,
          e,sub_self,mul_zero]
    · exact ⟨1,oneW,rfl,fun j e=>False.elim (can (e ▸ j.property))⟩
  choose v hV atQ atSample using pick
  let d : T → K := ∏ k : Fin m,v k
  have dMem (S : Finset (Fin m)) : (∏ k∈S,v k)∈W := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using oneW
    | @insert k S outside ih =>
      rw [Finset.prod_insert outside]
      exact closed _ (hV k) _ ih
  have dIn : d∈X.map R := dMem Finset.univ
  obtain ⟨u,hu,e⟩ := Submodule.mem_map.mp dIn
  let z := profileIndicator F t*u
  have zIn : z∈X := mask u hu
  have dQ : d q=1 := by
    rw [show d=(∏ k : Fin m,v k) from rfl,Finset.prod_apply]
    exact Finset.prod_eq_one (fun k _=>atQ k)
  have ut : u t=1 := by
    have h := congrFun e q
    simpa only [restrict,q,dQ] using h
  have nz : z t=1 := by
    simp only [z,Pi.mul_apply,profileIndicator_of_eq (ProfileEq.refl t),ut,mul_one]
  have before (k : Fin m) : z (sample k)=0 := by
    by_cases same : ProfileEq F (sample k) t
    · let j : T := ⟨sample k,profileSiteOf_eq_iff.mpr same⟩
      have zeroD : d j=0 := by
        rw [show d=(∏ i : Fin m,v i) from rfl,Finset.prod_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (atSample k j rfl)
      have eq := congrFun e j
      have uq : u (sample k)=0 := by simpa only [restrict,j,zeroD] using eq
      simp only [z,Pi.mul_apply,uq,mul_zero]
    · simp only [z,Pi.mul_apply,profileIndicator_of_ne same,zero_mul]
  have zl := congrFun (observes z zIn before) t
  rw [nz,Pi.zero_apply] at zl
  exact one_ne_zero zl

#print axioms local_algebra_profile_matches_sample

end
end RKResearch.Certified.Graded
