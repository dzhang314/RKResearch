module

public import RKCert.ReviewedNative.SufficientGradedFlags

@[expose] public section

/-! A dual-moment sufficient criterion for order eleven on the actual reviewed
tree and tableau APIs. The high rows require only coefficient spans of small
degree; the two exceptional low A-actions and the scalar D360 calculations
are left as explicit algebraic inputs. -/
namespace RKResearch.Certified.Graded.DualMoment11

open scoped Matrix
variable {ι R : Type*} [Fintype ι] [CommRing R]

abbrev read (q x : ι → R) (j : ℕ) := row (q * x^j)

/-- Origin plus the two moment ceilings, with the first three bands zero. -/
def band (o : ι) (b g x : ι → R) (d : ℕ) : Submodule R (ι → R) where
  carrier := {v | (d < 3 → v=0) ∧ v o=0 ∧
    (∀ k, k+d≤10 → read b x k v=0) ∧ (∀ k, k+d≤7 → read g x k v=0)}
  zero_mem' := ⟨fun _ => rfl,rfl,by simp,by simp⟩
  add_mem' := by
    rintro v u ⟨vd,vo,vb,vg⟩ ⟨ud,uo,ub,ug⟩
    exact ⟨fun h => by rw [vd h,ud h,add_zero], by simp [vo,uo],
      fun k hk => by rw [map_add,vb k hk,ub k hk,zero_add],
      fun k hk => by rw [map_add,vg k hk,ug k hk,zero_add]⟩
  smul_mem' := by
    rintro a v ⟨vd,vo,vb,vg⟩
    exact ⟨fun h => by rw [vd h,smul_zero], by simp [vo],
      fun k hk => by simp [vb k hk], fun k hk => by simp [vg k hk]⟩

theorem mem_band {o : ι} {b g x v : ι → R} {d : ℕ} :
    v ∈ band o b g x d ↔ (d<3 → v=0) ∧ v o=0 ∧
      (∀ k, k+d≤10 → read b x k v=0) ∧ (∀ k, k+d≤7 → read g x k v=0) := Iff.rfl

private theorem read_pad (q x c v : ι → R) (a l : R)
    (aff : ∀ i, c i = a+l*x i) (k : ℕ) :
    read q x k (c*v) = a*read q x k v + l*read q x (k+1) v := by
  simp only [read,row_apply,dotProduct,Pi.mul_apply,Pi.pow_apply,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [aff, pow_succ]
  ring

private theorem read_zero_support (q x v u : ι → R) (k : ℕ)
    (h : ∀ i, q i * v i=0) : read q x k (v*u)=0 := by
  change ∑ i, (q i * x i^k) * (v i*u i)=0
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (q i*v i)*(x i^k*u i) := by ring
    _ = 0 := by rw [h,zero_mul]

theorem band_mono {o : ι} {b g x : ι → R} {d f : ℕ} (h : d≤f) :
    band o b g x d ≤ band o b g x f := by
  intro v hv
  obtain ⟨hs,ho,hw,hg⟩ := mem_band.mp hv
  exact mem_band.mpr ⟨fun ht => hs (by omega),ho,
    fun i hi => hw _ (by omega),fun i hi => hg _ (by omega)⟩

/-- Exactly the low scalar and two-dimensional basis information used in
the mathematical proof. The operator need only be checked on two columns. -/
structure EarlyBasis (A : Matrix ι ι R) (b g x : ι → R) (o : ι) where
  e : ι → R
  h : ι → R
  rep3 : ∀ v ∈ band o b g x 3, ∃ a : R, v = a • e
  rep4 : ∀ v ∈ band o b g x 4, ∃ a l : R, v = a • e + l • h
  gZero : ∀ i, g i*e i=0
  Ae : mat A e ∈ band o b g x 4
  Ah : mat A h ∈ band o b g x 5

theorem EarlyBasis.step {A : Matrix ι ι R} {b g x : ι → R} {o : ι}
    (B : EarlyBasis A b g x o) (d : ℕ) (hd : d=3 ∨ d=4)
    {v : ι → R} (hv : v∈band o b g x d) : mat A v∈band o b g x (d+1) := by
  rcases hd with rfl | rfl
  · obtain ⟨a,rfl⟩ := B.rep3 v hv
    rw [map_smul]; exact (band _ _ _ _ _).smul_mem a B.Ae
  · obtain ⟨a,l,rfl⟩ := B.rep4 v hv
    rw [map_add,map_smul,map_smul]
    exact (band _ _ _ _ _).add_mem
      ((band _ _ _ _ _).smul_mem a (band_mono (by decide : 4≤5) B.Ae))
      ((band _ _ _ _ _).smul_mem l B.Ah)

theorem EarlyBasis.ghostSupport {A : Matrix ι ι R} {b g x : ι → R} {o : ι}
    (B : EarlyBasis A b g x o) {v : ι → R} (hv : v ∈ band o b g x 3) :
    ∀ i, g i*v i=0 := by
  obtain ⟨a,rfl⟩ := B.rep3 v hv
  intro i
  change g i*(a*B.e i)=0
  calc
    _ = a*(g i*B.e i) := by ring
    _ = 0 := by rw [B.gZero,mul_zero]

/-- The sums encode polynomial coefficient caps rather than requiring that
each action already be known to be in the next band. -/
structure Data (A : Matrix ι ι R) (b g x : ι → R) (o : ι) where
  affine : ∃ a l : R, ∀ i, nodes A i = a+l*x i
  origin : ∀ v : ι → R, v o=0 → mat A v o=0
  weightedAdj : ∀ k≤4, ∃ uw ug : ℕ → R, ∀ v : ι → R,
    read b x k (mat A v) =
      (∑ i ∈ Finset.range (k+2), uw i * read b x i v) +
      (∑ i ∈ Finset.range (k-1), ug i * read g x i v)
  ghostAdj : ∀ k≤1, ∃ ug : ℕ → R, ∃ a : R, ∀ v : ι → R,
    read g x k (mat A v) = a*v o + ∑ i ∈ Finset.range (k+2), ug i * read g x i v
  weightedSupport : ∀ d≤5, ∀ v ∈ band o b g x d, ∀ i, b i*v i=0
  early : EarlyBasis A b g x o
  primitive : ∀ j, j+1<11 →
    ((j+1 : ℕ) : R) • mat A ((nodes A)^j) - (nodes A)^(j+1) ∈ band o b g x (j+1)
  scalar : ∀ j, j<11 → ((j+1 : ℕ) : R) * row b ((nodes A)^j) = 1

namespace Data
variable {A : Matrix ι ι R} {b g x : ι → R} {o : ι} (H : Data A b g x o)
include H

theorem stepC {d} {v : ι → R} (hv : v∈band o b g x d) :
    nodes A*v∈band o b g x (d+1) := by
  obtain ⟨a,l,hc⟩ := H.affine
  obtain ⟨hs,ho,hw,hg⟩ := mem_band.mp hv
  apply mem_band.mpr
  exact ⟨fun h => by rw [hs (by omega),mul_zero], by simp [ho],
    fun k hk => by rw [read_pad _ _ _ _ a l hc,hw k (by omega),hw (k+1) (by omega)]; simp,
    fun k hk => by rw [read_pad _ _ _ _ a l hc,hg k (by omega),hg (k+1) (by omega)]; simp⟩

theorem stepA {d} (hd : d+1<11) {v : ι → R} (hv : v∈band o b g x d) :
    mat A v∈band o b g x (d+1) := by
  by_cases tiny : d<3
  · rw [(mem_band.mp hv).1 tiny,map_zero]; exact Submodule.zero_mem _
  by_cases early : d=3 ∨ d=4
  · exact H.early.step d early hv
  obtain ⟨_,ho,hw,hg⟩ := mem_band.mp hv
  refine mem_band.mpr ⟨by omega,H.origin v ho,?_,?_⟩
  · intro k hk
    obtain ⟨uw,ug,hadj⟩ := H.weightedAdj k (by omega)
    rw [hadj]
    have w : (∑ i ∈ Finset.range (k+2), uw i * read b x i v) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      rw [hw i (by omega),mul_zero]
    rw [w,zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [hg i (by omega),mul_zero]
  · intro k hk
    obtain ⟨ug,a,hadj⟩ := H.ghostAdj k (by omega)
    rw [hadj,ho,mul_zero,zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [hg i (by omega),mul_zero]

theorem mulBand {d e} {v u : ι → R} (hde : d+e<11)
    (hv : v∈band o b g x d) (hu : u∈band o b g x e) :
    v*u∈band o b g x (d+e) := by
  by_cases vd : d<3
  · rw [(mem_band.mp hv).1 vd,zero_mul]; exact Submodule.zero_mem _
  by_cases ue : e<3
  · rw [(mem_band.mp hu).1 ue,mul_zero]; exact Submodule.zero_mem _
  refine mem_band.mpr ⟨by omega, by simp [(mem_band.mp hv).2.1],?_,?_⟩
  · intro k _
    by_cases h : d≤5
    · exact read_zero_support _ _ _ _ k (H.weightedSupport d h v hv)
    · rw [mul_comm v u]
      exact read_zero_support _ _ _ _ k (H.weightedSupport e (by omega) u hu)
  · intro k hk
    have low : d=3 ∨ e=3 := by omega
    rcases low with rfl | rfl
    · exact read_zero_support _ _ _ _ k (H.early.ghostSupport hv)
    · rw [mul_comm v u]
      exact read_zero_support _ _ _ _ k (H.early.ghostSupport hu)

/-- The public conclusion uses RKResearch.HasOrder and its actual Φ and
FiniteRootedTree, through the existing denominator-free forest induction. -/
theorem hasOrder : HasOrder 11 A b := by
  apply SufficientFlags.hasOrder
  exact { band := band o b g x
          stepA := fun {_} hd {_} hv => H.stepA hd hv
          stepC := fun {_} _ {_} hv => H.stepC hv
          mulBand := fun {_ _} hd {_ _} hv hu => H.mulBand hd hv hu
          primitive := H.primitive
          silent := fun {d} hd {v} hv => by
            simpa [read] using (mem_band.mp hv).2.2.1 0 (by omega)
          scalar := H.scalar }

end Data
end RKResearch.Certified.Graded.DualMoment11

#print axioms RKResearch.Certified.Graded.DualMoment11.Data.hasOrder
