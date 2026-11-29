module

public import RKCert.ReviewedNative.DIRK11DualMomentFlag

@[expose] public section

/-! Rank-two transfer for a moving dirty clock in an order-eleven dual flag.
All statements conclude order in the actual RKResearch API. -/
namespace RKResearch.Certified.Graded.DualMoment11

open scoped Matrix
variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The literal matrix with entries column i times row j. -/
def outer (col cov : ι → R) : Matrix ι ι R := fun i j => col i * cov j

theorem outer_apply (col cov v : ι → R) :
    mat (outer col cov) v = row cov v • col := by
  ext i
  simp only [mat_apply, Matrix.mulVec, row_apply, dotProduct, outer, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A two-outer-product update takes values only in the two displayed columns. -/
theorem two_range (A : Matrix ι ι R) (a u h q : ι → R) (U : Submodule R (ι → R))
    (ha : a∈U) (hh : h∈U) (v : ι → R) :
    mat (A + outer a u + outer h q) v - mat A v ∈ U := by
  have eq : mat (A + outer a u + outer h q) v - mat A v =
      row u v • a + row q v • h := by
    change (A + outer a u + outer h q) *ᵥ v - A *ᵥ v = _
    rw [Matrix.add_mulVec, Matrix.add_mulVec]
    change mat A v + mat (outer a u) v + mat (outer h q) v - mat A v = _
    rw [outer_apply,outer_apply]
    abel
  rw [eq]
  exact U.add_mem (U.smul_mem _ ha) (U.smul_mem _ hh)

/-- Build the pre-existing sufficient flag from the old dual data so the
new tableau may use exactly the same bands even if its dirty clock moves. -/
def Data.flags {A : Matrix ι ι R} {b g x : ι → R} {o : ι} (H : Data A b g x o) :
    SufficientFlags 11 A b where
  band := band o b g x
  stepA := fun {_} hd {_} hv => H.stepA hd hv
  stepC := fun {_} _ {_} hv => H.stepC hv
  mulBand := fun {_ _} hd {_ _} hv hu => H.mulBand hd hv hu
  primitive := H.primitive
  silent := fun {d} hd {v} hv => by
    simpa [read] using (mem_band.mp hv).2.2.1 0 (by omega)
  scalar := H.scalar

/-- The grade-(j+1) native primitive. -/
abbrev birth (A : Matrix ι ι R) (j : ℕ) : ι → R :=
  ((j+1 : ℕ):R) • mat A ((nodes A)^j) - (nodes A)^(j+1)

/-- Dirty support is invisible to the two weighted functionals and the origin. -/
theorem dirty_mem {dirty o : ι} {b g x : ι → R} (od : o≠dirty)
    (bw : b dirty=0) (gw : g dirty=0) (v : ι → R)
    (s : ∀ i, i≠dirty → v i=0) : v∈band o b g x 3 := by
  have annih (f : ι → R) (fh : f dirty=0) (k : ℕ) : read f x k v = 0 := by
    change ∑ i, (f i*x i^k)*v i=0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hd : i=dirty
    · simp [hd,fh]
    · simp [s i hd]
  exact mem_band.mpr ⟨by omega,s o od,fun k _ => annih _ bw k,fun k _ => annih _ gw k⟩

/-- At every grade, the entire change of primitive is in the fixed fourth band. -/
theorem Data.birth_change_four {A A' : Matrix ι ι R} {b g x : ι → R} {o : ι}
    (H : Data A b g x o) (dirty : ι)
    (only : ∀ v : ι → R, (∀ i, i≠dirty → v i=0) → v∈band o b g x 3)
    (clocks : ∀ i, i≠dirty → nodes A' i=nodes A i)
    (rangeA : ∀ v, mat A' v-mat A v∈band o b g x 4) (j : ℕ) :
    birth A' j - birth A j ∈ band o b g x 4 := by
  let U := band o b g x
  let c := nodes A
  let c' := nodes A'
  have powmem (m : ℕ) : c'^m-c^m∈U 3 := by
    apply only
    intro i hi
    simp [c,c',clocks i hi]
  have ar : mat A' (c'^j)-mat A (c'^j)∈U 4 := rangeA _
  have aq : mat A (c'^j-c^j)∈U 4 := H.stepA (d:=3) (by decide) (powmem j)
  have ca : mat A' (c'^j)-mat A (c^j)∈U 4 := by
    have both := (U 4).add_mem ar aq
    rw [map_sub] at both
    simpa only [sub_add_sub_cancel] using both
  have c4 : c'^(j+1)-c^(j+1)∈U 4 := band_mono (by decide : 3≤4) (powmem _)
  let k : R := (j+1 : ℕ)
  have change : k • (mat A' (c'^j)-mat A (c^j))-(c'^(j+1)-c^(j+1))∈U 4 :=
    (U 4).sub_mem ((U 4).smul_mem _ ca) c4
  convert change using 1
  rw [smul_sub]
  dsimp [birth,k,c,c']
  abel

/-- New low primitives, off-dirty row sums and small update range are
sufficient. No membership at grade four or higher is an input for a new
primitive, and no new weighted moment is an input at any grade. -/
theorem Data.move {A A' : Matrix ι ι R} {b g x : ι → R} {o : ι}
    (H : Data A b g x o) (dirty : ι)
    (only : ∀ v : ι → R, (∀ i, i≠dirty → v i=0) → v∈band o b g x 3)
    (clocks : ∀ i, i≠dirty → nodes A' i=nodes A i)
    (rangeA : ∀ v, mat A' v-mat A v∈band o b g x 4)
    (low : ∀ j, j<3 →
      ((j+1 : ℕ):R) • mat A' ((nodes A')^j)-(nodes A')^(j+1)∈band o b g x (j+1)) :
    HasOrder 11 A' b := by
  let U := band o b g x
  let c := nodes A
  let c' := nodes A'
  have powmem (m : ℕ) : c'^m-c^m∈U 3 := by
    apply only
    intro i hi
    simp [c,c',clocks i hi]
  have padmem (v : ι → R) : c'*v-c*v∈U 3 := by
    apply only
    intro i hi
    simp [c,c',clocks i hi]
  apply SufficientFlags.hasOrder
  refine { band := U
           stepA := ?_
           stepC := ?_
           mulBand := fun {_ _} hd {_ _} h₁ h₂ => H.mulBand hd h₁ h₂
           primitive := ?_
           silent := fun {d} hd {v} hv => H.flags.silent (d:=d) hd hv
           scalar := ?_ }
  · intro d hd v hv
    by_cases tiny : d<3
    · rw [(mem_band.mp hv).1 tiny,map_zero]; exact Submodule.zero_mem _
    have m : mat A' v-mat A v∈U (d+1) := band_mono (by omega) (rangeA v)
    simpa only [sub_add_cancel] using (U (d+1)).add_mem m (H.stepA hd hv)
  · intro d hd v hv
    by_cases tiny : d<3
    · rw [(mem_band.mp hv).1 tiny,mul_zero]; exact Submodule.zero_mem _
    have m : c'*v-c*v∈U (d+1) := band_mono (by omega) (padmem v)
    have old : c*v ∈ U (d+1) := H.stepC hv
    change c'*v ∈ U (d+1)
    simpa only [sub_add_cancel] using (U (d+1)).add_mem m old
  · intro j hj
    by_cases tiny : j<3
    · exact low j tiny
    have delta : birth A' j-birth A j∈U (j+1) :=
      band_mono (by omega : 4≤j+1) (H.birth_change_four dirty only clocks rangeA j)
    have old : birth A j∈U (j+1) := H.primitive j hj
    change birth A' j∈U (j+1)
    simpa only [sub_add_cancel] using (U (j+1)).add_mem delta old
  · intro j hj
    have hz := H.flags.silent (d:=3) (by decide) (powmem j)
    rw [map_sub,sub_eq_zero] at hz
    change ((j+1:ℕ):R) * row b (c'^j) = 1
    rw [hz]
    exact H.scalar j hj

/-- Usable rank-two specialization: no range proof is needed when both
explicit columns of the update are in grade four. -/
theorem Data.move_two {A : Matrix ι ι R} {b g x : ι → R} {o : ι}
    (H : Data A b g x o) (dirty : ι)
    (a u h q : ι → R) (ha : a∈band o b g x 4) (hh : h∈band o b g x 4)
    (only : ∀ v : ι → R, (∀ i, i≠dirty → v i=0) → v∈band o b g x 3)
    (clocks : ∀ i, i≠dirty → nodes (A+outer a u+outer h q) i=nodes A i)
    (low : ∀ j, j<3 → ((j+1 : ℕ):R) • mat (A+outer a u+outer h q)
      ((nodes (A+outer a u+outer h q))^j)-(nodes (A+outer a u+outer h q))^(j+1)
        ∈band o b g x (j+1)) :
    HasOrder 11 (A+outer a u+outer h q) b :=
  H.move dirty only clocks (two_range A a u h q _ ha hh) low

/-- Concrete low-grade specialization. Apart from the old certificate, the
support/unit guards and the off-dirty row sums, only three new scalar
primitive evaluations are needed: E₂(dirty), E₂(y), E₃(y). -/
theorem Data.move_three_reads {A : Matrix ι ι R} {b g x : ι → R} {o : ι}
    (H : Data A b g x o) (dirty y : ι) (od : o≠dirty)
    (bw : b dirty=0) (gw : g dirty=0)
    (es : ∀ i, i≠dirty → H.early.e i=0) (yd : y≠dirty) (hy : IsUnit (H.early.h y))
    (a u h q : ι → R) (ha : a∈band o b g x 4) (hh : h∈band o b g x 4)
    (clocks : ∀ i, i≠dirty → nodes (A+outer a u+outer h q) i=nodes A i)
    (d2 : birth (A+outer a u+outer h q) 1 dirty=0)
    (y2 : birth (A+outer a u+outer h q) 1 y=0)
    (y3 : birth (A+outer a u+outer h q) 2 y=0) :
    HasOrder 11 (A+outer a u+outer h q) b := by
  let A' := A+outer a u+outer h q
  let U := band o b g x
  have only := dirty_mem (x:=x) od bw gw
  have cut {v : ι → R} (v4 : v∈U 4) (vy : v y=0) : ∀ i, i≠dirty → v i=0 := by
    obtain ⟨k,l,rfl⟩ := H.early.rep4 v v4
    have z : l*H.early.h y=0 := by simpa [es y yd] using vy
    have zl := hy.mul_left_eq_zero.mp z
    intro i hd
    simp [es i hd,zl]
  have in4 (j : ℕ) (lt : j<3) : birth A' j∈U 4 := by
    have delta : birth A' j-birth A j ∈ U 4 :=
      H.birth_change_four dirty only clocks (two_range A a u h q _ ha hh) j
    have old : birth A j ∈ U 4 := band_mono (by omega : j+1≤4) (H.primitive j (by omega))
    simpa only [sub_add_cancel] using (U 4).add_mem delta old
  apply H.move_two dirty a u h q ha hh only clocks
  intro j hj
  change birth A' j ∈ U (j+1)
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl | rfl | rfl
  · have e1 : birth A' 0=0 := by simp [birth,nodes]
    rw [e1]; exact Submodule.zero_mem _
  · have support := cut (in4 1 (by decide)) y2
    have e2 : birth A' 1 = 0 := by
      funext i
      by_cases h : i=dirty
      · subst i; exact d2
      · exact support i h
    rw [e2]; exact Submodule.zero_mem _
  · exact only _ (cut (in4 2 (by decide)) y3)

end RKResearch.Certified.Graded.DualMoment11

#print axioms RKResearch.Certified.Graded.DualMoment11.Data.move_three_reads
