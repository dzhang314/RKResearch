module
public import RKCert.ReviewedNative.OrderThreePrefixRing
public import RKCert.ReviewedNative.SemilocalUniversalWidth

@[expose] public section
namespace RKResearch.Certified.OrderThreeIndividualWidth
open RKResearch FiniteRootedTree PrefixRowModule OrderThreePrefixRing SemilocalUniversalWidth
open scoped Matrix Classical BigOperators FiniteRootedTree
noncomputable section
variable {R : Type*} [CommRing R]

/-- If D is a Boolean defect, the two forbidden values for z never
exhaust a residue field, including the two-element field. -/
theorem field_avoids {K : Type*} [Field K] (D : K) (hD : D∈defectIdeal K) :
    ∃ z : K,z≠0 ∧ D*z-1≠0 := by
  by_cases h : D=1
  · subst D
    have hex : ∃ z : K,z^2-z≠0 := by
      by_contra! hz
      have hb : defectIdeal K≤⊥ := by
        unfold defectIdeal
        apply Ideal.span_le.mpr
        rintro _ ⟨x,rfl⟩
        change x^2-x ∈ (⊥ : Ideal K)
        rw [hz x]
        exact Submodule.zero_mem _
      have h1 := hb hD
      exact one_ne_zero h1
    obtain ⟨z,hz⟩ := hex
    refine ⟨z,?_,?_⟩
    · intro hz0; simp [hz0] at hz
    · intro hz1
      have he : z=1 := sub_eq_zero.mp (by simpa using hz1)
      simp [he] at hz
  · exact ⟨1,one_ne_zero,by simpa [sub_eq_zero] using h⟩

theorem defect_quotient_mem (J : Ideal R) (D : R) (hD : D∈defectIdeal R) :
    Ideal.Quotient.mk J D∈defectIdeal (R ⧸ J) := by
  change D∈Ideal.span _ at hD
  induction hD using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,rfl⟩ := hx
    rw [map_sub,map_pow]
    exact Ideal.subset_span ⟨Ideal.Quotient.mk J z,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (defectIdeal (R ⧸ J)).add_mem hx hy
  | smul a x _ hx => simpa only [smul_eq_mul,map_mul] using (defectIdeal (R ⧸ J)).mul_mem_left _ hx

theorem unit_of_avoids_maximals (x : R) (h : ∀ J : Ideal R, J.IsMaximal→x∉J) :
    IsUnit x := by
  by_contra hn
  have hne : Ideal.span ({x}:Set R)≠⊤ := fun he=>hn (Ideal.span_singleton_eq_top.mp he)
  obtain ⟨J,hJ,hsub⟩ := Ideal.exists_le_maximal _ hne
  exact h J hJ (hsub (Ideal.subset_span (by simp)))

/-- Simultaneous avoidance at every maximal ideal yields two units
in the original semilocal coefficient ring. -/
theorem semilocal_avoids [Finite {J : Ideal R // J.IsMaximal}] (D : R)
    (hD : D∈defectIdeal R) : ∃ z : R,IsUnit z ∧ IsUnit (D*z-1) := by
  classical
  let I := {J : Ideal R // J.IsMaximal}
  letI : Fintype I := Fintype.ofFinite _
  have hex (i : I) : ∃ z : R,
      Ideal.Quotient.mk i.val z≠0 ∧ Ideal.Quotient.mk i.val (D*z-1)≠0 := by
    letI : i.val.IsMaximal := i.property
    letI := Ideal.Quotient.field i.val
    obtain ⟨z,h1,h2⟩ := field_avoids (Ideal.Quotient.mk i.val D) (defect_quotient_mem i.val D hD)
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨r,hr ▸ h1,by simpa only [map_sub,map_mul,map_one,hr] using h2⟩
  choose r hr using hex
  have hp : Pairwise (fun i j : I=>IsCoprime i.val j.val) := by
    intro i j hij
    letI : i.val.IsMaximal := i.property
    letI : j.val.IsMaximal := j.property
    exact Ideal.isCoprime_of_isMaximal (fun h=>hij (Subtype.ext h))
  obtain ⟨z,hz⟩ := Ideal.exists_forall_sub_mem_ideal hp r
  have he (i : I) : Ideal.Quotient.mk i.val z=Ideal.Quotient.mk i.val (r i) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz i)
  refine ⟨z,unit_of_avoids_maximals _ ?_,unit_of_avoids_maximals _ ?_⟩
  · intro J hJ hn
    let i : I := ⟨J,hJ⟩
    apply (hr i).1
    rw [←he i]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  · intro J hJ hn
    let i : I := ⟨J,hJ⟩
    have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    apply (hr i).2
    simp only [map_sub,map_mul,map_one] at *
    rw [←he i]
    exact hzero

/-- The complete four elementary weights of the prescribed three-stage
explicit tableau, with only two division-free equations on its
parameters. -/
theorem three_stage_read (T M D L u w a : R)
    (hD : w*(u^2-u)=D) (hL : w*a=L) :
    let b2 := M-w*u
    let A : Matrix (Fin 3) (Fin 3) R := !![0,0,0;1,0,0;u-a,a,0]
    let b : Fin 3→R := ![T-b2-w,b2,w]
    (∀ i j,i≤j→A i j=0) ∧ read3 (outputPrefix A b 3)=![T,M,M+D,L] := by
  dsimp only
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · funext i
    fin_cases i <;>
      simp [read3,outputPrefix,t1,t2,tB,tC,Φ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
      first | (ring; done) | linear_combination hD | linear_combination hL

/-- One individually feasible cutoff-three prescription always has
an explicit three-stage realization over a semilocal ring. -/
theorem semilocal_individual_three [Finite {J : Ideal R // J.IsMaximal}]
    (f : Prefix R 3) (hf : f∈feasible R 3) :
    ∃ A : Matrix (Fin 3) (Fin 3) R,∃ b : Fin 3→R,
      (∀ i j,i≤j→A i j=0) ∧ outputPrefix A b 3=f := by
  let T := read3 f 0
  let M := read3 f 1
  let D := delta f
  let L := read3 f 3
  obtain ⟨z,hz,huz⟩ := semilocal_avoids D (feasible_delta_mem f hf)
  let u := D*z
  have hden : IsUnit (z*(u-1)) := hz.mul huz
  let w : R := ↑hden.unit⁻¹
  have hw : w*(z*(u-1))=1 := by
    rw [←hden.unit_spec]
    exact Units.inv_mul hden.unit
  let a : R := (z*(u-1))*L
  have hD : w*(u^2-u)=D := by
    calc
      _ = D*(w*(z*(u-1))) := by dsimp [u]; ring
      _ = _ := by rw [hw,mul_one]
  have hL : w*a=L := by dsimp [a]; rw [←mul_assoc,hw,one_mul]
  let b2 := M-w*u
  let A : Matrix (Fin 3) (Fin 3) R := !![0,0,0;1,0,0;u-a,a,0]
  let b : Fin 3→R := ![T-b2-w,b2,w]
  have hh := three_stage_read T M D L u w a hD hL
  refine ⟨A,b,hh.1,read3_injective ?_⟩
  rw [hh.2]
  funext i
  fin_cases i <;> simp [T,M,D,L,delta]

/-- The worst individual width is at least three even without any
other order conditions: a two-stage explicit method has zero tall
three-vertex weight. -/
theorem two_stage_tall_zero (A : Matrix (Fin 2) (Fin 2) R) (b : Fin 2→R)
    (hA : ∀ i j,i≤j→A i j=0) : read3 (outputPrefix A b 3) 3=0 := by
  have he : A=!![0,0;A 1 0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA]
  conv_lhs => rw [he]
  simp [read3,outputPrefix,tC,Φ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem worst_case_three [Nontrivial R] :
    ∃ f : Prefix R 3,f∈feasible R 3 ∧
      ¬∃ A : Matrix (Fin 2) (Fin 2) R,∃ b : Fin 2→R,
        (∀ i j,i≤j→A i j=0) ∧ outputPrefix A b 3=f := by
  refine ⟨profile 0 1,profile_mem 0 1,?_⟩
  rintro ⟨A,b,hA,hb⟩
  have hz := two_stage_tall_zero A b hA
  rw [hb,profile_read3] at hz
  exact one_ne_zero hz


end
end RKResearch.Certified.OrderThreeIndividualWidth
