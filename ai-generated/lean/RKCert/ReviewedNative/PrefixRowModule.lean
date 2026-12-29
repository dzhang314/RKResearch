module
public import RKCert.ReviewedNative.PrefixLayers

@[expose] public section
namespace RKResearch.Certified.PrefixRowModule
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
section Semiring
variable (R : Type*) [CommSemiring R]

abbrev Prefix (p : ℕ) := {t : FiniteRootedTree // t.order.val≤p}→R

def extend {p : ℕ} (z : Prefix R p) (t : FiniteRootedTree) : R :=
  if h : t.order.val≤p then z ⟨t,h⟩ else 0

/-- Evaluate the multiset of root branches using prescribed extension
values. No restriction on the stage matrix or on the coefficient ring
enters this recursion. -/
def rootMonomial (z : FiniteRootedTree→R) : FiniteRootedTree→R
  | .leaf => 1
  | .butcherProduct t u => rootMonomial z t * z u

def rootRow {p : ℕ} (z : Prefix R p) : Prefix R (p+1) :=
  fun t=>rootMonomial R (extend R z) t.val

/-- The possible output module is computed recursively by taking the
span of the root monomials evaluated on the preceding output module. -/
def feasible : (p : ℕ)→Submodule R (Prefix R p)
  | 0 => ⊤
  | p+1 => Submodule.span R (Set.range (fun z : feasible p=>rootRow R z.val))

theorem rootMonomial_congr {p : ℕ} (z w : FiniteRootedTree→R)
    (h : ∀ t,t.order.val≤p → z t=w t) (t : FiniteRootedTree)
    (ht : t.order.val≤p+1) :
    rootMonomial R z t=rootMonomial R w t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ih _ =>
    have ht0:=t.order.pos
    have hu0:=u.order.pos
    simp only [order,PNat.add_coe] at ht
    rw [rootMonomial,rootMonomial,ih (by omega),h u (by omega)]

variable {R}
variable {ι : Type*} [Fintype ι]

def outputPrefix (A : Matrix ι ι R) (b : ι→R) (p : ℕ) : Prefix R p :=
  fun t=>b ⬝ᵥΦ t.val A

def stagePrefix (A : Matrix ι ι R) (i : ι) (p : ℕ) : Prefix R p :=
  fun t=>Φ t.val A i

theorem rootMonomial_stage (A : Matrix ι ι R) (i : ι) (t : FiniteRootedTree) :
    rootMonomial R (fun u=>(A*ᵥΦ u A) i) t=Φ t A i := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht _ => simp only [rootMonomial,Φ,Pi.mul_apply,ht]

theorem rootRow_output_row (A : Matrix ι ι R) (i : ι) (p : ℕ) :
    rootRow R (outputPrefix A (A i) p)=stagePrefix A i (p+1) := by
  funext t
  change rootMonomial R (extend R (outputPrefix A (A i) p)) t.val=Φ t.val A i
  rw [←rootMonomial_stage A i]
  apply rootMonomial_congr R _ _ _ _ t.property
  intro u hu
  simp [extend,hu,outputPrefix,Matrix.mulVec]

theorem outputPrefix_sum (A : Matrix ι ι R) (b : ι→R) (p : ℕ) :
    outputPrefix A b p=∑ i,b i • stagePrefix A i p := by
  funext t
  simp [outputPrefix,stagePrefix,dotProduct,Finset.sum_apply,Pi.smul_apply]

theorem stagePrefix_mem (A : Matrix ι ι R) (i : ι) (p : ℕ) :
    stagePrefix A i p∈feasible R p := by
  induction p generalizing i with
  | zero => trivial
  | succ p ih =>
    have ih' (j : ι) : stagePrefix A j p∈feasible R p := by
      exact ih j
    have hx : outputPrefix A (A i) p∈feasible R p := by
      rw [outputPrefix_sum]
      exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (ih' j))
    rw [←rootRow_output_row]
    exact Submodule.subset_span ⟨⟨_,hx⟩,rfl⟩

theorem outputPrefix_mem (A : Matrix ι ι R) (b : ι→R) (p : ℕ) :
    outputPrefix A b p∈feasible R p := by
  rw [outputPrefix_sum]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (stagePrefix_mem A i p))


/-- Every finite choice of stage labels can be converted to Fin labels. -/
def realizable {p : ℕ} (f : Prefix R p) : Prop :=
  ∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R, ∃ b,outputPrefix A b p=f

theorem outputPrefix_reindex {κ : Type*} [Fintype κ] (e : κ≃ι)
    (A : Matrix ι ι R) (b : ι→R) (p : ℕ) :
    outputPrefix (A.submatrix e e) (b∘e) p=outputPrefix A b p := by
  funext t
  simp only [outputPrefix,←TreeOrderEquiv.stage e A t.val]
  exact Equiv.sum_comp e (fun j=>b j*Φ t.val A j)

theorem realizable_output (A : Matrix ι ι R) (b : ι→R) (p : ℕ) :
    realizable (outputPrefix A b p) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_,A.submatrix e e,b∘e,outputPrefix_reindex e A b p⟩

theorem realizable_zero (p : ℕ) : realizable (0 : Prefix R p) := by
  refine ⟨1,0,0,?_⟩
  funext t
  simp [outputPrefix]

theorem realizable_smul {p : ℕ} {f : Prefix R p} (hf : realizable f) (a : R) :
    realizable (a • f) := by
  obtain ⟨s,A,b,rfl⟩:=hf
  refine ⟨s,A,a • b,?_⟩
  funext t
  simp [outputPrefix,smul_dotProduct]

theorem blockDiagonal_Φ {κ : Type*} [Fintype κ]
    (A : Matrix ι ι R) (B : Matrix κ κ R) (t : FiniteRootedTree) :
    Φ t (Matrix.fromBlocks A 0 0 B)=Sum.elim (Φ t A) (Φ t B) := by
  induction t with
  | leaf => funext i; cases i <;> rfl
  | butcherProduct t u ht hu =>
    simp only [Φ,ht,hu,Matrix.fromBlocks_mulVec]
    funext i
    cases i <;> simp [Function.comp_def]

theorem realizable_add {p : ℕ} {f g : Prefix R p} (hf : realizable f) (hg : realizable g) :
    realizable (f+g) := by
  obtain ⟨s,A,b,rfl⟩:=hf
  obtain ⟨k,B,d,rfl⟩:=hg
  have h := realizable_output (Matrix.fromBlocks A 0 0 B) (Sum.elim b d) p
  have hEq : outputPrefix (Matrix.fromBlocks A 0 0 B) (Sum.elim b d) p=
      outputPrefix A b p+outputPrefix B d p := by
    funext t
    simp only [outputPrefix,Pi.add_apply,blockDiagonal_Φ,Matrix.dotProduct_block]
    rfl
  rw [hEq] at h
  exact h

/-- Append a stage with the given output coefficients as its input row. -/
def appendTap (b : ι→R) : Matrix Unit ι R := fun _ j=>b j

def appended (A : Matrix ι ι R) (b : ι→R) : Matrix (ι⊕Unit) (ι⊕Unit) R :=
  Matrix.fromBlocks A 0 (appendTap b) 0

theorem appended_Φ_old (A : Matrix ι ι R) (b : ι→R) (t : FiniteRootedTree) :
    Φ t (appended A b) ∘ Sum.inl=Φ t A := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    funext i
    simp only [Function.comp_apply,Φ,Pi.mul_apply] at *
    have h : (Φ t (appended A b)) (Sum.inl i)=Φ t A i := congrFun ht i
    rw [h]
    have hact : appended A b *ᵥ Φ u (appended A b)=
        Sum.elim (A*ᵥ(Φ u (appended A b)∘Sum.inl))
          ((appendTap b)*ᵥ(Φ u (appended A b)∘Sum.inl)) := by
      change Matrix.fromBlocks A (0:Matrix ι Unit R) (appendTap b) (0:Matrix Unit Unit R) *ᵥ _ = _
      rw [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero,add_zero]
    rw [hact,hu]
    rfl

theorem appended_extension (A : Matrix ι ι R) (b : ι→R) (t : FiniteRootedTree) :
    (appended A b *ᵥ Φ t (appended A b)) (Sum.inr ())=b ⬝ᵥ Φ t A := by
  change (Matrix.fromBlocks A (0:Matrix ι Unit R) (appendTap b)
    (0:Matrix Unit Unit R) *ᵥ Φ t (appended A b)) (Sum.inr ())=_
  rw [Matrix.fromBlocks_mulVec]
  change ((appendTap b) *ᵥ (Φ t (appended A b)∘Sum.inl) +
    (0:Matrix Unit Unit R)*ᵥ(Φ t (appended A b)∘Sum.inr)) ()=_
  rw [Matrix.zero_mulVec,add_zero,appended_Φ_old]
  rfl

theorem realizable_rootRow {p : ℕ} {z : Prefix R p} (hz : realizable z) :
    realizable (rootRow R z) := by
  obtain ⟨s,A,b,rfl⟩:=hz
  let M := appended A b
  let d : Fin s⊕Unit→R := Pi.single (Sum.inr ()) 1
  have h := realizable_output M d (p+1)
  have he : outputPrefix M d (p+1)=rootRow R (outputPrefix A b p) := by
    funext t
    change d ⬝ᵥΦ t.val M=rootMonomial R (extend R (outputPrefix A b p)) t.val
    rw [show d ⬝ᵥΦ t.val M=Φ t.val M (Sum.inr ()) by simp [d,dotProduct]]
    rw [←rootMonomial_stage M (Sum.inr ())]
    apply rootMonomial_congr R _ _ _ _ t.property
    intro u hu
    rw [appended_extension A b u]
    simp [extend,hu,outputPrefix]
  rwa [he] at h

/-- Complete recursive realization criterion; the reverse implication
constructs a finite tableau with no division. -/
theorem realizable_iff_mem {p : ℕ} (f : Prefix R p) :
    realizable f ↔ f∈feasible R p := by
  constructor
  · rintro ⟨s,A,b,rfl⟩
    exact outputPrefix_mem A b p
  · induction p with
    | zero =>
      intro _
      have hf : f=0 := by
        funext t
        exfalso
        have ht:=t.val.order.pos
        have hh:=t.property
        omega
      rw [hf]
      exact realizable_zero 0
    | succ p ih =>
      intro hf
      change f∈Submodule.span R _ at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z,rfl⟩:=hx
        exact realizable_rootRow (ih z.val z.property)
      | zero => exact realizable_zero _
      | add x y _ _ hx hy => exact realizable_add hx hy
      | smul a x _ hx => exact realizable_smul hx a



/-- The same recursively generated module characterizes explicit
realizability over every commutative semiring. -/
theorem erk_iff_mem {p : ℕ} (hp : 0<p) (f : Prefix R p) :
    (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R, ∃ b,
      (∀ i j,i≤j → A i j=0) ∧ outputPrefix A b p=f) ↔ f∈feasible R p := by
  constructor
  · rintro ⟨s,A,b,_,rfl⟩
    exact outputPrefix_mem A b p
  · intro hf
    obtain ⟨s,A,b,rfl⟩:=(realizable_iff_mem f).mpr hf
    obtain ⟨A',b',hA,hb⟩:=PrefixLayers.exists_erk_prefix A b p hp
    exact ⟨p*s,A',b',hA,by funext t; exact hb t.val t.property⟩


/-- The output coefficients act linearly on the prescribed prefix. -/
def outputMap (A : Matrix ι ι R) (p : ℕ) : (ι→R)→ₗ[R] Prefix R p where
  toFun b := outputPrefix A b p
  map_add' b c := by funext t; simp [outputPrefix,add_dotProduct]
  map_smul' a b := by funext t; simp [outputPrefix,smul_dotProduct]

theorem outputMap_range (A : Matrix ι ι R) (p : ℕ) :
    (outputMap A p).range=Submodule.span R (Set.range (fun i=>stagePrefix A i p)) := by
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    change outputPrefix A b p∈_
    rw [outputPrefix_sum]
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    funext t
    simp only [outputMap,LinearMap.coe_mk,AddHom.coe_mk,outputPrefix,stagePrefix,dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h
      exact (h (Finset.mem_univ i)).elim

/-- Finitely many separately realizable assignments admit a single
matrix with varying output coefficients, by disjoint block sums. -/
theorem covers_finset {p : ℕ} (S : Finset (Prefix R p))
    (h : ∀ f∈S,realizable f) :
    ∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R,
      ∀ f∈S, f∈(outputMap A p).range := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨s,A,hA⟩:=ih (fun f hf=>h f (Finset.mem_insert_of_mem hf))
    obtain ⟨k,B,d,hd⟩:=h x (Finset.mem_insert_self _ _)
    let M := Matrix.fromBlocks A 0 0 B
    let e := (Fintype.equivFin (Fin s⊕Fin k)).symm
    refine ⟨_,M.submatrix e e,?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with hr | hr
    · subst f
      refine ⟨Sum.elim 0 d ∘ e,?_⟩
      change outputPrefix (M.submatrix e e) (Sum.elim 0 d ∘ e) p=x
      rw [outputPrefix_reindex]
      funext t
      change Sum.elim 0 d ⬝ᵥ Φ t.val (Matrix.fromBlocks A 0 0 B)=x t
      rw [blockDiagonal_Φ,Matrix.dotProduct_block]
      simpa [outputPrefix,Function.comp_def] using congrFun hd t
    · obtain ⟨b,hb⟩:=hA f hr
      refine ⟨Sum.elim b 0 ∘ e,?_⟩
      change outputPrefix (M.submatrix e e) (Sum.elim b 0 ∘ e) p=f
      rw [outputPrefix_reindex]
      funext t
      change Sum.elim b 0 ⬝ᵥ Φ t.val (Matrix.fromBlocks A 0 0 B)=f t
      rw [blockDiagonal_Φ,Matrix.dotProduct_block]
      simpa [outputMap,outputPrefix,Function.comp_def] using congrFun hb t

/-- Fixed-matrix universality is equivalent to finite generation of
the feasible module. -/
theorem universal_iff_fg (p : ℕ) :
    (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R,(outputMap A p).range=feasible R p) ↔
      (feasible R p).FG := by
  constructor
  · rintro ⟨s,A,hA⟩
    rw [←hA,outputMap_range,Submodule.fg_def]
    exact ⟨_,Set.finite_range _,rfl⟩
  · intro hf
    obtain ⟨S,hS,hspan⟩:=Submodule.fg_def.mp hf
    obtain ⟨s,A,hA⟩:=covers_finset hS.toFinset (by
      intro f hf
      apply (realizable_iff_mem f).mpr
      rw [←hspan]
      exact Submodule.subset_span (by simpa using hf))
    refine ⟨s,A,le_antisymm ?_ ?_⟩
    · rintro _ ⟨b,rfl⟩
      exact outputPrefix_mem A b p
    · rw [←hspan,Submodule.span_le]
      intro f hf
      exact hA f (by simpa using hf)

/-- Finite generation also characterizes existence of an explicit
universal matrix; the conversion is uniform in output coefficients. -/
theorem universal_erk_iff_fg {p : ℕ} (hp : 0<p) :
    (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R,
      (∀ i j,i≤j → A i j=0) ∧ (outputMap A p).range=feasible R p) ↔
      (feasible R p).FG := by
  constructor
  · rintro ⟨s,A,_,h⟩
    exact (universal_iff_fg p).mp ⟨s,A,h⟩
  · intro hf
    obtain ⟨s,A,hA⟩:=(universal_iff_fg p).mpr hf
    obtain ⟨B,hB,hout⟩:=PrefixLayers.exists_erk_prefix_uniform A p hp
    refine ⟨p*s,B,hB,le_antisymm ?_ ?_⟩
    · rintro _ ⟨b,rfl⟩
      exact outputPrefix_mem B b p
    · rw [←hA]
      rintro _ ⟨b,rfl⟩
      obtain ⟨d,hd⟩:=hout b
      exact ⟨d,by funext t; exact hd t.val t.property⟩


end Semiring
section Shifted
variable {R : Type*} [CommRing R]

/-- A prescribed common diagonal, including a nonunit, does not change
the set of realizable finite prefixes. -/
theorem sdirk_iff_mem {p : ℕ} (hp : 0<p) (a : R) (f : Prefix R p) :
    (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R, ∃ b,
      (∀ i j,i<j → A i j=0) ∧ (∀ i,A i i=a) ∧ outputPrefix A b p=f) ↔ f∈feasible R p := by
  constructor
  · rintro ⟨s,A,b,_,_,rfl⟩
    exact outputPrefix_mem A b p
  · intro hf
    obtain ⟨s,A,b,rfl⟩:=(realizable_iff_mem f).mpr hf
    obtain ⟨A',b',hA,hd,hb⟩:=PrefixLayers.exists_sdirk_prefix A b p hp a
    exact ⟨p*s,A',b',hA,hd,by funext t; exact hb t.val t.property⟩


theorem universal_sdirk_iff_fg {p : ℕ} (hp : 0<p) (a : R) :
    (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R,
      (∀ i j,i<j → A i j=0) ∧ (∀ i,A i i=a) ∧
      (outputMap A p).range=feasible R p) ↔ (feasible R p).FG := by
  constructor
  · rintro ⟨s,A,_,_,h⟩
    exact (universal_iff_fg p).mp ⟨s,A,h⟩
  · intro hf
    obtain ⟨s,A,hA⟩:=(universal_iff_fg p).mpr hf
    obtain ⟨B,hB,hd,hout⟩:=PrefixLayers.exists_sdirk_prefix_uniform A p hp a
    refine ⟨p*s,B,hB,hd,le_antisymm ?_ ?_⟩
    · rintro _ ⟨b,rfl⟩
      exact outputPrefix_mem B b p
    · rw [←hA]
      rintro _ ⟨b,rfl⟩
      obtain ⟨d,hd⟩:=hout b
      exact ⟨d,by funext t; exact hd t.val t.property⟩


end Shifted

end
end RKResearch.Certified.PrefixRowModule
