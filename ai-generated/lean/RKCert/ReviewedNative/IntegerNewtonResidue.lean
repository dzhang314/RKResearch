module
public import RKCert.ReviewedNative.IntegerNewtonQuotient
public import RKCert.ReviewedNative.DiagonalResidueRank
public import RKCert.ReviewedNative.SemilocalUniversalWidth

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonResidue
open RKResearch FiniteRootedTree PrefixRowModule FiniteFieldPrefixCodes SignatureHeightModel
open IntegerNewtonTree IntegerNewtonUniversal IntegerNewtonQuotient DiagonalResidueRank
open ResidueOptimalWidth Module
open scoped Matrix Classical BigOperators FiniteRootedTree
noncomputable section

/-- Diagonal-times-unimodular presentation, under any coefficient map. -/
theorem mapped_matrix_kernel {ι L : Type*} [Fintype ι] [CommRing L]
    (B : Matrix ι ι ℤ) (a : ι→ℤ) (G : Matrix ι ι ℤ)
    (hB : B=Matrix.diagonal a * G) (hdet : G.det=1)
    (f : ℤ→+*L) (x : ι→L) :
    (∀ j,∑ i,x i*f (B i j)=0) ↔ ∀ i,x i*f (a i)=0 := by
  classical
  have hd : IsUnit (G.map f).det := by
    change IsUnit (f.mapMatrix G).det
    rw [←f.map_det,hdet,map_one]; exact isUnit_one
  have hmap : B.map f=Matrix.diagonal (f∘a)*G.map f := by
    rw [hB,Matrix.map_mul]
    congr 1
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have he : x ᵥ* B.map f=(fun i=>x i*f (a i)) ᵥ* G.map f := by
    rw [hmap,←Matrix.vecMul_vecMul]
    congr 1
    funext i
    rw [Matrix.vecMul_diagonal]
    rfl
  constructor
  · intro hx
    have hz : x ᵥ* B.map f=0 := funext hx
    rw [he] at hz
    have hh := congrArg (fun v=>v ᵥ* (G.map f)⁻¹) hz
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hd,Matrix.vecMul_one,Matrix.zero_vecMul] at hh
    exact fun i=>congrFun hh i
  · intro hx
    have hzero : (fun i=>x i*f (a i))=0 := funext hx
    have hh : x ᵥ* B.map f=0 := by rw [he,hzero,Matrix.zero_vecMul]
    exact fun j=>congrFun hh j

variable (p : ℕ) {L : Type*} [CommRing L]
local notation "q" => Ordinary.gridSize (p+1)
local notation "hq" => Ordinary.gridSize_large (p+1)
local notation "T" => T' p
local instance : Fintype T := Fintype.ofFinite _

def quotientRows (f : ℤ→+*L) (hf : Function.Surjective f) :
    (T→L) →ₗ[L] feasible L (p+1) :=
  LinearMap.codRestrict _
    { toFun := fun x t=>∑ i,x i*f (B p i (c p t.val))
      map_add' := by intro x y; funext t; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a x; funext t; simp [mul_assoc,Finset.mul_sum] }
    (fun x=>(quotient_transformed_iff p f hf _).mpr ⟨x,fun _=>rfl⟩)

theorem quotientRows_surjective (f : ℤ→+*L) (hf : Function.Surjective f) :
    Function.Surjective (quotientRows p f hf) := by
  intro y
  obtain ⟨x,hx⟩ := (quotient_transformed_iff p f hf y.val).mp y.property
  exact ⟨x,Subtype.ext (funext fun t=>(hx t).symm)⟩

theorem quotientRows_kernel (f : ℤ→+*L) (hf : Function.Surjective f) (x : T→L) :
    quotientRows p f hf x=0 ↔ ∀ i,x i*f (symmetry p i)=0 := by
  classical
  obtain ⟨G,hG,hdet⟩ := tree_symmetry_factorization p
  rw [←mapped_matrix_kernel (B p) (symmetry p) G hG hdet f x]
  constructor
  · intro h j
    have h' := congrArg (fun z : feasible L (p+1)=>z.val (rep q hq p j)) h
    change (∑ i,x i*f (B p i (c p (rep q hq p j).val)))=0 at h'
    have he : c p (rep q hq p j).val=j := classOf_rep q hq p j
    exact (congrArg (fun k : T=>∑ i,x i*f (B p i k)) he).symm.trans h'
  · intro h
    apply Subtype.ext
    funext t
    exact h _

theorem quotient_residue_rank (f : ℤ→+*L) (hf : Function.Surjective f)
    (J : Ideal L) [J.IsMaximal] :
    finrank (L ⧸ J) (PrefixReduction J (p+1)) =
      Nat.card (live J (fun i=>f (symmetry p i))) := by
  exact finrank_live J _ _ (quotientRows_surjective p f hf) (quotientRows_kernel p f hf)

end
end RKResearch.Certified.IntegerNewtonResidue
