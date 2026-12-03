module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor

@[expose] public section
namespace RKResearch.Certified.Graded
open Module
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- The true cubic zero-profile column space has dimension exactly two;
there is no output-weight support or stage-clock distinctness premise. -/
theorem cubic_rank_two_of_ten (h : HasOrder 8 A b) (width : s≤10)
    (low : A.IsLowerTriangular) (non : ∀ i,A i i≠0) :
    finrank K (zeroSpace A 3)=2 := by
  have split:=treeSpace_rank_eq_of_separation h (q:=3) (by decide) (coeff_separated h (by decide))
  have first:=nonsingular_rank_step h low non 3 2 (by decide) (by decide)
  have second:=nonsingular_rank_step h low non 5 0 (by decide) (by decide)
  have head : 6≤finrank K (treeSpace A 3):=parityCensus_le_finrank h low non 3 (by decide)
  have last : finrank K (treeSpace A 7)≤s:=by
    simpa only [finrank_fin_fun] using (Submodule.finrank_le (treeSpace A 7))
  change 3+finrank K (treeSpace A 3)≤finrank K (treeSpace A 5) at first
  change 1+finrank K (treeSpace A 5)≤finrank K (treeSpace A 7) at second
  omega

/-- Two literal coordinate values determine a column in a two-dimensional
space when the first two columns have nonzero triangular readout. -/
theorem zero_from_two_reads {I : Type*} [Fintype I] {U : Submodule K (I→K)}
    (cap : finrank K U≤2) {u v z : I→K} (um : u∈U) (vm : v∈U) (zm : z∈U)
    {i j : I} (ui : u i≠0) (vi : v i=0) (vj : v j≠0) (zi : z i=0) (zj : z j=0) : z=0 := by
  let read : U→ₗ[K] K×K := {
    toFun := fun f=>(f.val i,f.val j)
    map_add' := fun _ _=>rfl
    map_smul' := fun _ _=>rfl }
  have onto : Function.Surjective read:=by
    intro x
    let a:=x.1/u i
    let t:=(x.2-a*u j)/v j
    have x0 : a*u i=x.1:=div_mul_cancel₀ _ ui
    have x1 : t*v j=x.2-a*u j:=div_mul_cancel₀ _ vj
    refine ⟨⟨a • u+t • v,U.add_mem (U.smul_mem _ um) (U.smul_mem _ vm)⟩,Prod.ext ?_ ?_⟩
    · change a*u i+t*v i=x.1
      rw [vi,mul_zero,add_zero,x0]
    · change a*u j+t*v j=x.2
      rw [x1]
      abel
  have low:=LinearMap.finrank_le_finrank_of_surjective onto
  have size : finrank K (K×K)=2:=by simp [Module.finrank_prod]
  have inj:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=read) (show finrank K U=finrank K (K×K) by omega)).mpr onto
  have vanish : read ⟨z,zm⟩=read 0 := Prod.ext zi zj
  exact congrArg Subtype.val (inj vanish)

end RKResearch.Certified.Graded
