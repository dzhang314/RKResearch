module

public import RKCert.ReviewedNative.DIRK11DualMomentFlag
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! The finite-support geometry underlying the D360 dual flag.
The proof uses only units of node gaps and of individual ghost weights.
In particular no cardinal-weight positivity, field choice, or division
by a potentially nonunit determinant is hidden in this bridge. -/
namespace RKResearch.Certified.Graded.DualMoment11

open scoped Matrix
open Matrix

variable {ι R : Type*} [Fintype ι]

section Ring
variable [CommRing R]

/-- An indexed sum of transpose Vandermonde moments can vanish only
on the zero column when every difference of distinct nodes is a unit. -/
theorem transpose_vandermonde_zero {n : ℕ} (s u : Fin n → R)
    (gap : ∀ i j, i≠j → IsUnit (s i-s j))
    (mom : ∀ k : Fin n, (∑ i : Fin n, u i * s i^(k:ℕ))=0) : u=0 := by
  have hd : IsUnit (vandermonde s).det := by
    rw [det_vandermonde]
    apply IsUnit.prod_iff.mpr
    intro i _
    apply IsUnit.prod_iff.mpr
    intro j hj
    exact gap j i (Finset.mem_Ioi.mp hj).ne'
  have hv : u ᵥ* vandermonde s = 0 := by
    funext k
    simpa only [vecMul, dotProduct, vandermonde_apply, Pi.zero_apply] using mom k
  calc
    u = u ᵥ* (1 : Matrix (Fin n) (Fin n) R) := (vecMul_one u).symm
    _ = u ᵥ* (vandermonde s * (vandermonde s)⁻¹) := by rw [mul_nonsing_inv _ hd]
    _ = 0 := by rw [← vecMul_vecMul, hv, zero_vecMul]

/-- Transfer the square cancellation to any finite stage index type.
It only requires support of the product being tested, not support or
invertibility of each factor separately. -/
theorem moment_support_zero {n : ℕ} (s : Fin n ↪ ι) (x f : ι → R)
    (gap : ∀ i j, i≠j → IsUnit (x (s i)-x (s j)))
    (tail : ∀ i, i∉Set.range s → f i=0)
    (mom : ∀ k : Fin n, (∑ i, f i * x i^(k:ℕ))=0) : f=0 := by
  classical
  have cut (k : Fin n) : ∑ i : Fin n, f (s i) * x (s i)^(k:ℕ) = 0 := by
    calc
      _ = ∑ i ∈ Finset.univ.map s, f i*x i^(k:ℕ) :=
        (Finset.sum_map Finset.univ s (fun i => f i*x i^(k:ℕ))).symm
      _ = ∑ i, f i*x i^(k:ℕ) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        rw [tail i (fun ⟨j,hj⟩ => hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)),zero_mul]
      _ = 0 := mom k
  have hv := transpose_vandermonde_zero (x ∘ s) (f ∘ s) gap cut
  funext i
  by_cases mem : i∈Set.range s
  · obtain ⟨j,rfl⟩ := mem
    exact congrFun hv j
  · exact tail i mem

theorem read_eq_moment (f x v : ι → R) (k : ℕ) :
    read f x k v = ∑ i, (f i * v i) * x i^k := by
  change (∑ i, (f i*x i^k)*v i)=_
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A stage called "weighted" here need not have a positive weight.
Only the seventh support bound and the six non-origin labels
matter for the cancellation of all weight-supported defects. -/
structure SupportGeometry (b g x : ι → R) (o : ι) where
  pure : Fin 6 ↪ ι
  ghost : Fin 5 ↪ ι
  dirty : ι
  pureWeight : ∀ j, IsUnit (b (pure j))
  pureGap : ∀ i j, i≠j → IsUnit (x (pure i)-x (pure j))
  ghostWeight : ∀ j, IsUnit (g (ghost j))
  ghostGap : ∀ i j, i≠j → IsUnit (x (ghost i)-x (ghost j))
  ghostDirty : ∀ j, ghost j≠dirty
  dirtyG : g dirty=0
  bOutside : ∀ i, i≠o → i∉Set.range pure → b i=0
  cover : ∀ i, i=o ∨ i=dirty ∨ i∈Set.range pure ∨ i∈Set.range ghost

namespace SupportGeometry

variable {b g x : ι → R} {o : ι} (S : SupportGeometry b g x o)
include S

/-- This supplies the exact Data.weightedSupport field. The origin
coordinate vanishes already, so only six (not seven) equations are used. -/
theorem weightedSupport (d : ℕ) (hd : d≤5) (v : ι → R)
    (hv : v∈band o b g x d) : ∀ i, b i*v i=0 := by
  have z : (fun i => b i*v i)=0 := by
    apply moment_support_zero S.pure x _ S.pureGap
    · intro i outside
      by_cases atOrigin : i=o
      · subst i
        rw [(mem_band.mp hv).2.1,mul_zero]
      · rw [S.bOutside i atOrigin outside,zero_mul]
    · intro k
      rw [← read_eq_moment]
      exact (mem_band.mp hv).2.2.1 _ (by have := k.isLt; omega)
  exact congrFun z

theorem pureZero {d : ℕ} (hd : d≤5) {v : ι → R}
    (hv : v∈band o b g x d) (j : Fin 6) : v (S.pure j)=0 :=
  (S.pureWeight j).mul_right_eq_zero.mp (S.weightedSupport d hd v hv _)

/-- Grade three is supported only at the dirty stage. -/
theorem gradeThree {v : ι → R} (hv : v∈band o b g x 3)
    (i : ι) (hi : i≠S.dirty) : v i=0 := by
  have ghostZero : (fun i => g i*v i)=0 := by
    apply moment_support_zero S.ghost x _ S.ghostGap
    · intro j jh
      rcases S.cover j with rfl | rfl | ⟨k,rfl⟩ | impossible
      · rw [(mem_band.mp hv).2.1,mul_zero]
      · rw [S.dirtyG,zero_mul]
      · rw [S.pureZero (by decide) hv k,mul_zero]
      · exact (jh impossible).elim
    · intro k
      rw [← read_eq_moment]
      exact (mem_band.mp hv).2.2.2 _ (by have := k.isLt; omega)
  rcases S.cover i with rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact (mem_band.mp hv).2.1
  · exact (hi rfl).elim
  · exact S.pureZero (by decide) hv j
  · exact (S.ghostWeight j).mul_right_eq_zero.mp (congrFun ghostZero _)

/-- At grade four a vector vanishing at one chosen ghost is supported
only at the dirty stage. This is a four-column Vandermonde, not a rank hypothesis. -/
theorem gradeFourCut {v : ι → R} (hv : v∈band o b g x 4)
    (j : Fin 5) (atGhost : v (S.ghost j)=0) (i : ι) (hi : i≠S.dirty) : v i=0 := by
  let cut : Fin 4 ↪ ι := (Fin.succAboveEmb j).trans S.ghost
  have gh : ∀ i k, i≠k → IsUnit (x (cut i)-x (cut k)) := by
    intro i k h
    exact S.ghostGap _ _ (fun hh => h ((Fin.succAboveEmb j).injective hh))
  have ghostZero : (fun i => g i*v i)=0 := by
    apply moment_support_zero cut x _ gh
    · intro l lh
      rcases S.cover l with rfl | rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · rw [(mem_band.mp hv).2.1,mul_zero]
      · rw [S.dirtyG,zero_mul]
      · rw [S.pureZero (by decide) hv k,mul_zero]
      · by_cases hkj : k=j
        · subst k
          rw [atGhost,mul_zero]
        · have hx := Fin.exists_succAbove_eq hkj
          obtain ⟨k₀,h₀⟩ := hx
          exact (lh ⟨k₀, congrArg S.ghost h₀⟩).elim
    · intro k
      rw [← read_eq_moment]
      exact (mem_band.mp hv).2.2.2 _ (by have := k.isLt; omega)
  rcases S.cover i with rfl | rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact (mem_band.mp hv).2.1
  · exact (hi rfl).elim
  · exact S.pureZero (by decide) hv k
  · exact (S.ghostWeight k).mul_right_eq_zero.mp (congrFun ghostZero _)

open Classical in
/-- The canonical dirty-stage column. -/
noncomputable def dirtyColumn : ι → R := fun i => if i=S.dirty then 1 else 0

omit [Fintype ι] in
theorem dirtyColumn_eval (i : ι) (hi : i≠S.dirty) :
    S.dirtyColumn i=0 := by classical simp [dirtyColumn, hi]

omit [Fintype ι] in
theorem dirtyColumn_at : S.dirtyColumn S.dirty=1 := by
  classical simp [dirtyColumn]

omit [Fintype ι] in
theorem rep_dirty {v : ι → R} (vh : ∀ i, i≠S.dirty → v i=0) :
    v=v S.dirty • S.dirtyColumn := by
  funext i
  by_cases hi : i=S.dirty
  · subst i
    simp [dirtyColumn_at]
  · simp [vh i hi,dirtyColumn_eval _ _ hi]

/-- Construct the two low basis models required by Data from a
single candidate fourth-band vector (e.g. the normalized barycentric
ghost column) and the two concrete action reads. -/
noncomputable def earlyBasis (A : Matrix ι ι R) (h : ι → R)
    (h4 : h∈band o b g x 4) (j : Fin 5) (hunit : IsUnit (h (S.ghost j)))
    (Ae : mat A S.dirtyColumn∈band o b g x 4)
    (Ah : mat A h∈band o b g x 5) : EarlyBasis A b g x o where
  e := S.dirtyColumn
  h := h
  rep3 := fun v hv => ⟨v S.dirty, S.rep_dirty (S.gradeThree hv)⟩
  rep4 := by
    intro v hv
    obtain ⟨l, hl⟩ := hunit.exists_left_inv
    let t : R := v (S.ghost j)*l
    have ht : t*h (S.ghost j)=v (S.ghost j) := by
      dsimp [t]
      rw [mul_assoc,hl,mul_one]
    let w := v-t • h
    have w4 : w∈band o b g x 4 :=
      (band o b g x 4).sub_mem hv ((band o b g x 4).smul_mem t h4)
    have cut : w (S.ghost j)=0 := by change _-t*h (S.ghost j)=0; rw [ht,sub_self]
    have rep := S.rep_dirty (S.gradeFourCut w4 j cut)
    refine ⟨w S.dirty,t,?_⟩
    rw [←rep]
    exact (sub_add_cancel v (t • h)).symm
  gZero := by
    intro i
    by_cases hi : i=S.dirty
    · subst i; rw [S.dirtyG,zero_mul]
    · rw [S.dirtyColumn_eval i hi,mul_zero]
  Ae := Ae
  Ah := Ah


end SupportGeometry
end Ring

namespace SupportGeometry
section Barycentric
variable [Field R] {b g x : ι → R} {o : ι} (S : SupportGeometry b g x o)
include S

/-- Explicit weighted barycentric kernel generator on the actual five
ghosts. Here inverses only enter through the selected unit weights
and distinct node gaps. Its normalization is optional. -/
noncomputable def barycentric (i : ι) : R := by
  classical
  exact if h : i ∈ Set.range S.ghost then
    Lagrange.nodalWeight Finset.univ (x ∘ S.ghost) h.choose / g i else 0

omit [Fintype ι] in
theorem barycentric_on (j : Fin 5) :
    S.barycentric (S.ghost j) =
      Lagrange.nodalWeight Finset.univ (x ∘ S.ghost) j / g (S.ghost j) := by
  classical
  let ok : S.ghost j ∈ Set.range S.ghost := ⟨j,rfl⟩
  rw [barycentric, dite_eq_left ok]
  rw [S.ghost.injective ok.choose_spec]

omit [Fintype ι] in
theorem barycentric_off (i : ι) (hi : i∉Set.range S.ghost) : S.barycentric i=0 := by
  classical
  rw [barycentric,dite_eq_right hi]

omit [Fintype ι] in
private theorem ghost_injOn :
    Set.InjOn (x ∘ S.ghost) (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := by
  intro i _ j _ h
  by_contra ne
  have u := (S.ghostGap i j ne).ne_zero
  exact u (sub_eq_zero.mpr h)

omit [Fintype ι] in
/-- Four exact zero moments of the ghost numerator, extracted from
one top coefficient of the Lagrange interpolation identity. -/
private theorem nodalWeight_moment (k : ℕ) (hk : k<4) :
    (∑ i : Fin 5, Lagrange.nodalWeight Finset.univ (x ∘ S.ghost) i *
      (x (S.ghost i))^k)=0 := by
  classical
  let X : Polynomial R := Polynomial.X
  let site := x ∘ S.ghost
  have deg : (X^k).degree < ↑((Finset.univ : Finset (Fin 5)).card) := by
    simp only [X, Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hk.trans (by decide : 4<5)
  have interp := Lagrange.eq_interpolate (v:=site) S.ghost_injOn deg
  have ext := congrArg (fun p : Polynomial R => p.coeff 4) interp
  have body (i : Fin 5) :
      ((Lagrange.nodal (Finset.univ.erase i) site)).coeff 4=1 := by
    have d : (Lagrange.nodal (Finset.univ.erase i) site).natDegree=4 := by
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [←d,← Polynomial.leadingCoeff, Lagrange.nodal_monic]
  have lhs : (X^k).coeff 4=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [X])
  rw [lhs] at ext
  symm at ext
  rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C] at ext
  change (∑ i ∈ Finset.univ,
    Polynomial.C (Lagrange.nodalWeight Finset.univ site i) *
    (Lagrange.nodal Finset.univ site / (X - Polynomial.C (site i))) *
    Polynomial.C ((X^k).eval (site i))).coeff 4=0 at ext
  rw [Polynomial.finsetSum_coeff] at ext
  refine Eq.trans ?_ ext
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Lagrange.nodal_erase_eq_nodal_div (v:=site) hi]
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, body]
  simp [X,site]

omit [Fintype ι] in
theorem barycentric_unit (j : Fin 5) :
    IsUnit (S.barycentric (S.ghost j)) := by
  rw [S.barycentric_on]
  exact isUnit_iff_ne_zero.mpr (div_ne_zero
    (Lagrange.nodalWeight_ne_zero S.ghost_injOn (Finset.mem_univ _)) (S.ghostWeight j).ne_zero)

theorem barycentric_mem (HP : ∀ j, S.ghost j ≠ o) (Hbg : ∀ j, b (S.ghost j)=0) : S.barycentric ∈ band o b g x 4 := by
  classical
  refine mem_band.mpr ⟨by omega,S.barycentric_off o (fun ⟨j,e⟩ => HP j e),?_,?_⟩
  · intro k _
    rw [read_eq_moment]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ Set.range S.ghost
    · obtain ⟨j,rfl⟩ := hi
      rw [Hbg, zero_mul, zero_mul]
    · rw [S.barycentric_off i hi, mul_zero, zero_mul]
  · intro k hk
    rw [read_eq_moment]
    calc
      _ = ∑ i ∈ Finset.univ.map S.ghost, (g i * S.barycentric i)*x i^k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        rw [S.barycentric_off i (fun ⟨j,hj⟩ =>
          hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)),mul_zero,zero_mul]
      _ = ∑ i : Fin 5, Lagrange.nodalWeight Finset.univ (x ∘ S.ghost) i *
          (x (S.ghost i))^k := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        rw [S.barycentric_on]
        congr 1
        exact mul_div_cancel₀ _ (S.ghostWeight i).ne_zero
      _ = 0 := S.nodalWeight_moment k (by omega)

end Barycentric

end SupportGeometry

/-- The narrow matrix/primitive inputs left after the unit-support proof. -/
structure SupportInputs [CommRing R] (A : Matrix ι ι R) (b g x : ι → R) (o : ι) where
  affine : ∃ a l : R, ∀ i, nodes A i = a+l*x i
  origin : ∀ v : ι → R, v o=0 → mat A v o=0
  weightedAdj : ∀ k≤4, ∃ uw ug : ℕ → R, ∀ v : ι → R,
    read b x k (mat A v) =
      (∑ i ∈ Finset.range (k+2), uw i * read b x i v) +
      (∑ i ∈ Finset.range (k-1), ug i * read g x i v)
  ghostAdj : ∀ k≤1, ∃ ug : ℕ → R, ∃ a : R, ∀ v : ι → R,
    read g x k (mat A v) = a*v o + ∑ i ∈ Finset.range (k+2), ug i * read g x i v
  primitive : ∀ j, j+1<11 →
    ((j+1 : ℕ) : R) • mat A ((nodes A)^j) - (nodes A)^(j+1) ∈ band o b g x (j+1)
  scalar : ∀ j, j<11 → ((j+1 : ℕ) : R) * row b ((nodes A)^j) = 1

/-- The supported D360 layout constructs native dual Data with no given
low-grade basis, no supplied moments of h, and no support-rank proof. -/
noncomputable def SupportGeometry.data [Field R] {b g x : ι → R} {o : ι}
    (S : SupportGeometry b g x o) (A : Matrix ι ι R)
    (ghostOrigin : ∀ j, S.ghost j ≠ o) (ghostUnweighted : ∀ j, b (S.ghost j)=0)
    (Ae : mat A S.dirtyColumn ∈ band o b g x 4)
    (Ah : mat A S.barycentric ∈ band o b g x 5)
    (P : SupportInputs A b g x o) : Data A b g x o where
  affine := P.affine
  origin := P.origin
  weightedAdj := P.weightedAdj
  ghostAdj := P.ghostAdj
  weightedSupport := S.weightedSupport
  early := S.earlyBasis A S.barycentric (S.barycentric_mem ghostOrigin ghostUnweighted) 0
    (S.barycentric_unit 0) Ae Ah
  primitive := P.primitive
  scalar := P.scalar

theorem SupportGeometry.hasOrder [Field R] {b g x : ι → R} {o : ι}
    (S : SupportGeometry b g x o) (A : Matrix ι ι R)
    (ghostOrigin : ∀ j, S.ghost j ≠ o) (ghostUnweighted : ∀ j, b (S.ghost j)=0)
    (Ae : mat A S.dirtyColumn ∈ band o b g x 4)
    (Ah : mat A S.barycentric ∈ band o b g x 5)
    (P : SupportInputs A b g x o) : HasOrder 11 A b :=
  (S.data A ghostOrigin ghostUnweighted Ae Ah P).hasOrder

end RKResearch.Certified.Graded.DualMoment11

#print axioms RKResearch.Certified.Graded.DualMoment11.SupportGeometry.hasOrder
