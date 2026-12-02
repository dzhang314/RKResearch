module

public import RKPhysicalProfileClassIndicator
public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-! # Splitting an actual column space by its stable coordinate multipliers -/
namespace RKResearch.Certified.Graded

open Module Reverse
open scoped Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- The multiplier space need not be an algebra. Stability of the
other space under each of its members is enough for exact feature masks. -/
theorem profileIndicator_mul_mem {F X : Submodule K (Fin n → K)}
    (stable : ∀ g∈F, ∀ v∈X, g*v∈X) (i : Fin n) {v : Fin n → K} (hv : v∈X) :
    profileIndicator F i*v∈X := by
  classical
  have pick (j : Fin n) : ∃ g∈F, ¬ProfileEq F j i → g j≠g i := by
    by_cases h : ProfileEq F j i
    · exact ⟨0,F.zero_mem,fun bad=>(bad h).elim⟩
    · have hh : ∃ g∈F, g j≠g i := by
        by_contra! a
        exact h a
      obtain ⟨g,hg,b⟩ := hh
      exact ⟨g,hg,fun _=>b⟩
  choose g hg sep using pick
  let D (j k : Fin n) : K := if g j k=g j i then 1 else 0
  have dmul (j : Fin n) (u : Fin n → K) (hu : u∈X) : D j*u∈X :=
    clock_function_mem (c:=g j) (fun w hw=>stable _ (hg j) _ hw) (fun z=>if z=g j i then 1 else 0) hu
  have paid (S : Finset (Fin n)) : (∏ j∈S,D j)*v∈X := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty,one_mul] using hv
    | @insert j T outside ih =>
      rw [Finset.prod_insert outside,mul_assoc]
      exact dmul j _ ih
  have eq : (∏ j : Fin n,D j)=profileIndicator F i := by
    funext k
    rw [Finset.prod_apply]
    by_cases same : ProfileEq F k i
    · rw [profileIndicator_of_eq same]
      apply Finset.prod_eq_one
      intro j _
      simp [D,same _ (hg j)]
    · rw [profileIndicator_of_ne same]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [D,sep k same])
  rw [←eq]
  exact paid Finset.univ

/-- A physical stage is labelled by its whole evaluation on the
given feature space, rather than by an arbitrarily chosen scalar. -/
def profileLabel (F : Submodule K (Fin n → K)) (i : Fin n) : F → K :=
  fun v => v.val i

theorem profileLabel_eq_iff {F : Submodule K (Fin n → K)} {i j : Fin n} :
    profileLabel F i=profileLabel F j ↔ ProfileEq F i j :=
  ⟨fun h v hv=>congrFun h ⟨v,hv⟩,fun h=>funext (fun v=>h _ v.property)⟩

abbrev ProfileSite (F : Submodule K (Fin n → K)) := ↥(Finset.univ.image (profileLabel F))

def profileSiteOf (F : Submodule K (Fin n → K)) (i : Fin n) : ProfileSite F :=
  ⟨profileLabel F i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

theorem profileSiteOf_eq_iff {F : Submodule K (Fin n → K)} {i j : Fin n} :
    profileSiteOf F i=profileSiteOf F j ↔ ProfileEq F i j :=
  ⟨fun h=>profileLabel_eq_iff.mp (congrArg Subtype.val h),
    fun h=>Subtype.ext (profileLabel_eq_iff.mpr h)⟩

theorem profileSiteOf_surjective (F : Submodule K (Fin n → K)) :
    Function.Surjective (profileSiteOf F) := by
  intro x
  obtain ⟨i,_,h⟩ := Finset.mem_image.mp x.property
  exact ⟨i,Subtype.ext h⟩

abbrev ProfileFibre (F : Submodule K (Fin n → K)) (x : ProfileSite F) :=
  {i : Fin n // profileSiteOf F i=x}

def profileRestrict (F : Submodule K (Fin n → K)) (x : ProfileSite F) :
    (Fin n → K) →ₗ[K] ProfileFibre F x → K :=
  LinearMap.funLeft K K (Subtype.val : ProfileFibre F x → Fin n)

def profileColumns (F X : Submodule K (Fin n → K)) (x : ProfileSite F) :
    Submodule K (ProfileFibre F x → K) :=
  X.map (profileRestrict F x)

/-- Given exact stable masks, the actual space is exactly the product of
its unrestricted local reads. Matching each physical feature separately
suffices, not just an inequality over the sum of local dimensions. -/
theorem mem_profileColumns_iff
    {F X : Submodule K (Fin n → K)}
    (mask : ∀ i : Fin n, ∀ v∈X, profileIndicator F i*v∈X)
    {w : Fin n → K} :
    w∈X ↔ ∀ x : ProfileSite F, profileRestrict F x w∈profileColumns F X x := by
  classical
  refine ⟨fun hw x=>Submodule.mem_map_of_mem hw,?_⟩
  intro m
  choose t ht using profileSiteOf_surjective F
  have span (x : ProfileSite F) :
      ∃ v∈X, profileRestrict F x v=profileRestrict F x w :=
    Submodule.mem_map.mp (m x)
  choose v vin veq using span
  let piece (x : ProfileSite F) := profileIndicator F (t x)*v x
  have same (i : Fin n) (x : ProfileSite F) :
      ProfileEq F i (t x) ↔ profileSiteOf F i=x := by
    rw [←profileSiteOf_eq_iff,ht]
  have e : ∑ x : ProfileSite F,piece x=w := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single (profileSiteOf F i)]
    · let j : ProfileFibre F (profileSiteOf F i) := ⟨i,rfl⟩
      have eq : v (profileSiteOf F i) i=w i :=
        by simpa only [profileRestrict,LinearMap.funLeft_apply,j] using
          congrFun (veq (profileSiteOf F i)) j
      simp only [piece,Pi.mul_apply,profileIndicator_of_eq ((same i _).mpr rfl),one_mul,eq]
    · intro x _ hn
      simp only [piece,Pi.mul_apply,profileIndicator_of_ne (fun h=>
        hn ((same i x).mp h).symm),zero_mul]
    · simp
  rw [←e]
  exact X.sum_mem (fun x _=>mask _ _ (vin x))

private def profileProductSplit (F : Submodule K (Fin n → K)) :
    (Fin n → K) ≃ₗ[K] ((x : ProfileSite F) → ProfileFibre F x → K) :=
  (LinearEquiv.funCongrLeft K K (Equiv.sigmaFiberEquiv (profileSiteOf F))).trans
    (LinearEquiv.piCurry K (fun (x : ProfileSite F) (_ : ProfileFibre F x)=>K))

private theorem profileProductSplit_apply (F : Submodule K (Fin n → K))
    (w : Fin n → K) (x : ProfileSite F) :
    profileProductSplit F w x=profileRestrict F x w := rfl

private def profilePiSubtype {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] (N : ∀ i, Submodule K (V i)) :
    Submodule.pi Set.univ N ≃ₗ[K] ((i : ι) → ↥(N i)) where
  __ := Equiv.Set.univPi (fun i => (N i : Set (V i)))
  map_add' _ _ := by funext i; apply Subtype.ext; rfl
  map_smul' _ _ := by funext i; apply Subtype.ext; rfl

/-- The exact direct product decomposition on disjoint physical fibres. -/
@[no_expose] def profileColumnEquiv {F X : Submodule K (Fin n → K)}
    (mask : ∀ i : Fin n, ∀ v∈X, profileIndicator F i*v∈X) :
    X ≃ₗ[K] ((x : ProfileSite F) → ↥(profileColumns F X x)) := by
  let e := profileProductSplit F
  let N := fun x : ProfileSite F=>profileColumns F X x
  let Y := Submodule.pi Set.univ N
  have eq : X=Y.comap e.toLinearMap := by
    ext w
    rw [mem_profileColumns_iff mask]
    change (∀ x : ProfileSite F,profileRestrict F x w∈N x) ↔ e w∈Y
    simp only [Y,Submodule.mem_pi,Set.mem_univ,true_implies,e,profileProductSplit_apply]
  exact (LinearEquiv.ofEq _ _ eq).trans ((e.ofSubmodule' Y).trans (profilePiSubtype N))

/-- The codimension of the genuine space is the sum of the exact
physical deficits. An affine block is not charged for numerical
clock multiplicity outside that particular feature. -/
theorem finrank_annih_eq_sum_profileDeficits {F X : Submodule K (Fin n → K)}
    (mask : ∀ i : Fin n, ∀ v∈X, profileIndicator F i*v∈X) :
    finrank K (annih X)=
      ∑ x : ProfileSite F,(Fintype.card (ProfileFibre F x)-finrank K (profileColumns F X x)) := by
  classical
  have r : finrank K X=∑ x : ProfileSite F,finrank K (profileColumns F X x) :=
    (profileColumnEquiv mask).finrank_eq.trans (Module.finrank_pi_fintype K)
  have phys : (∑ x : ProfileSite F,Fintype.card (ProfileFibre F x))=n := by
    rw [←Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv (profileSiteOf F))).trans (Fintype.card_fin n)
  have d (x : ProfileSite F) :
      (Fintype.card (ProfileFibre F x)-finrank K (profileColumns F X x))+
      finrank K (profileColumns F X x)=Fintype.card (ProfileFibre F x) := by
    have h := finrank_annih (profileColumns F X x)
    omega
  have h := finrank_annih X
  rw [Fintype.card_fin] at h
  have e : finrank K (annih X)+finrank K X=
      (∑ x : ProfileSite F, (Fintype.card (ProfileFibre F x)-
        finrank K (profileColumns F X x)))+finrank K X := by
    rw [add_comm (finrank K (annih X)),h,r,←Finset.sum_add_distrib]
    exact phys.symm.trans (Finset.sum_congr rfl (fun x _=> (d x).symm))
  omega

#print axioms profileIndicator_mul_mem
#print axioms mem_profileColumns_iff
#print axioms profileColumnEquiv
#print axioms finrank_annih_eq_sum_profileDeficits

end
end RKResearch.Certified.Graded
