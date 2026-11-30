module
public import ERK12WidthEighteenPrefixTwoReads
public import ERKNativeTwoReadCapacity
public import ERK12WidthEighteenRawFibreFill

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Without a measured living coordinate, the whole measured
original clock fibre has at most one direction over the exact raw
core. The physical origin is living, so no raw anchor is lost.
A real later h-active slot may be used for the single correction;
that slot is still outside the measured mask if it was later. -/
theorem measured_only_raw_fibre_capacity_one
    (origin : b 0≠0) (cut : Fin 18) (x : ClockSite (nodes A))
    (rawPrefix : ∀ i : Fin 18,i < cut → nodes A i=(x:K) → b i=0) :
    let L := sharpPrefixFibreRead A cut x
    finrank K L.range-finrank K ((sharpRawAnchoredBalanced A b).map L)≤1 := by
  dsimp only
  let c := nodes A
  let y := reflectedClock A
  let h := quadraticSeed A b
  let a : K := 1-(x:K)
  let L := sharpPrefixFibreRead A cut x
  let G := sharpRawAnchoredBalanced A b
  have simple (v : Fin 18 → K) (vr : v∈ghostSpace b)
      (on : ∀ i,v i≠0 → y i=a) (mass : row h v=0) : v∈G := by
    have anchor : v 0=0 := (mul_eq_zero.mp (mem_ghostSpace.mp vr 0)).resolve_left origin
    refine mem_sharpRawAnchoredBalanced.mpr ⟨⟨vr,anchor⟩,fun u=>?_⟩
    change clockCharge h y v u=0
    rw [clockCharge_single_clock on,mass,ite_self]
  let masked (v : Fin 18 → K) : Fin 18 → K := fun i=>if i < cut ∧ c i=(x:K) then v i else 0
  have get (v : Fin 18 → K) : L (masked v)=L v := by
    funext i
    have atX : c i.val=(x:K) := congrArg Subtype.val i.property
    by_cases early : i.val < cut
    · simp [L,sharpPrefixFibreRead_apply,masked,early,atX]
    · simp [L,sharpPrefixFibreRead_apply,early]
  have raw (v : Fin 18 → K) : masked v∈ghostSpace b := by
    apply mem_ghostSpace.mpr
    intro i
    by_cases pass : i < cut ∧ c i=(x:K)
    · simp only [masked,ite_eq_left pass,rawPrefix i pass.1 pass.2,zero_mul]
    · simp only [masked,ite_eq_right pass,mul_zero]
  have label (v : Fin 18 → K) (i : Fin 18) (nz : masked v i≠0) : y i=a := by
    by_cases pass : i < cut ∧ c i=(x:K)
    · change (1:K)-c i=1-(x:K)
      rw [pass.2]
    · exact (nz (by simp [masked,pass])).elim
  by_cases active : ∃ j : Fin 18,b j=0 ∧ h j≠0 ∧ y j=a
  · obtain ⟨j,bj,hj,yj⟩ := active
    let e := coordinate (K:=K) j
    have er : e∈ghostSpace b := axis_in_ghostSpace bj
    let U := G.map L
    have range : L.range≤U ⊔ K ∙ L e := by
      rintro _ ⟨v,rfl⟩
      let p := row h (masked v)/h j
      let u := masked v-p • e
      have ur : u∈ghostSpace b := (ghostSpace b).sub_mem (raw v)
        ((ghostSpace b).smul_mem _ er)
      have uOn (i : Fin 18) (nz : u i≠0) : y i=a := by
        by_cases ij : i=j
        · rwa [ij]
        · have ei : e i=0 := by simp [e,coordinate,ij]
          have mv : masked v i≠0 := by
            intro zi
            exact nz (by simp [u,zi,ei])
          exact label v i mv
      have mass : row h u=0 := by
        change row h (masked v-(row h (masked v)/h j) • coordinate j)=0
        rw [map_sub,map_smul,row_coordinate,smul_eq_mul,div_mul_cancel₀ _ hj,sub_self]
      have paid := simple u ur uOn mass
      have eform : L u+p • L e=L v := by
        rw [show u=masked v-p • e from rfl,map_sub,map_smul,sub_add_cancel,get]
      exact Submodule.mem_sup.mpr ⟨L u,Submodule.mem_map_of_mem paid,
        p • L e,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),eform⟩
    have one := finrank_sup_one_vector_le U (L e)
    have le := Submodule.finrank_mono range
    change finrank K L.range-finrank K U≤1
    omega
  · have inside : L.range≤G.map L := by
      rintro _ ⟨v,rfl⟩
      rw [←get v]
      apply Submodule.mem_map_of_mem
      apply simple (masked v) (raw v) (label v)
      simp only [row_apply,dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      by_contra prod
      obtain ⟨hi,vi⟩ := mul_ne_zero_iff.mp prod
      exact active ⟨i,(mul_eq_zero.mp (mem_ghostSpace.mp (raw v) i)).resolve_right vi,
        hi,label v i vi⟩
    have le := Submodule.finrank_mono inside
    change finrank K L.range-finrank K (G.map L)≤1
    omega

/-- If the actual local E6 rank debit is two, some original row at
that clock in the measured prefix has a nonzero physical weight. -/
theorem measured_two_read_fibre_needs_living_row
    (origin : b 0≠0) (cut : Fin 18) (x : ClockSite (nodes A))
    (debit : let L := sharpPrefixFibreRead A cut x
      2≤finrank K ((treeSpace A 6).map L)-finrank K ((sharpRawAnchoredBalanced A b).map L)) :
    ∃ i : Fin 18,i < cut ∧ nodes A i=(x:K) ∧ b i≠0 := by
  by_contra no
  let L := sharpPrefixFibreRead A cut x
  have raw (i : Fin 18) (early : i < cut) (clock : nodes A i=(x:K)) : b i=0 := by
    by_contra live
    exact no ⟨i,early,clock,live⟩
  have cap := measured_only_raw_fibre_capacity_one origin cut x raw
  have incl : (treeSpace A 6).map L≤L.range :=
    (Submodule.map_mono le_top).trans (Submodule.map_top _).le
  have l := Submodule.finrank_mono incl
  change finrank K L.range-finrank K ((sharpRawAnchoredBalanced A b).map L)≤1 at cap
  change 2≤finrank K ((treeSpace A 6).map L)-finrank K ((sharpRawAnchoredBalanced A b).map L) at debit
  omega

#print axioms measured_only_raw_fibre_capacity_one
#print axioms measured_two_read_fibre_needs_living_row

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
