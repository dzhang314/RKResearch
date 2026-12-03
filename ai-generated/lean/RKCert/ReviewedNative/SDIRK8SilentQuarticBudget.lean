module

public import RKCert.ReviewedNative.SDIRK8QuarticLegendrePure
public import RKCert.ReviewedNative.GradedPhysicalWeightedAnnihilator

@[expose] public section
namespace RKResearch.Certified.Graded.MidpointFour
open Module
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

abbrev blind (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) :=
  zeroSpace A 4 ⊓ (diag b).ker

/-- One individually live non-Gaussian abscissa makes the blind
part of the physical quartic-defect space at most three-dimensional. -/
theorem rank_blind (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : ∀ i,A i i≠0) {z : Fin s} (bz : b z≠0) (other : gauss (nodes A z)≠0) :
    finrank K (blind A b)≤3 := by
  have proper : blind A b<zeroSpace A 4:=by
    apply lt_of_le_of_ne inf_le_left
    intro eq
    have h : (fun j=>gauss (nodes A j))∈blind A b:=by
      change (fun j=>gauss (nodes A j))∈zeroSpace A 4 ⊓ (diag b).ker
      rw [eq]
      exact gauss_pure o width low nz
    exact (mul_ne_zero bz other) (congrFun (show diag b (fun j=>gauss (nodes A j))=0 from h.2) z)
  have drop:=Submodule.finrank_lt_finrank_of_lt proper
  rw [(quartic_image_of_ten o width low nz).2.2] at drop
  omega

omit [CharZero K] in
theorem blind_product (o : HasOrder 8 A b) {d x : Fin s→K} (pure : d∈zeroSpace A 2)
    (off : ∀ i,b i*d i=0) (xmem : x∈treeSpace A 2) : d*x∈blind A b := by
  refine ⟨zeroSpace_mul_treeSpace o (by decide : 2+1≤8) pure xmem,?_⟩
  change diag b (d*x)=0
  ext i
  change b i*(d i*x i)=0
  rw [←mul_assoc,off,zero_mul]

/-- Three genuine ordinary evaluations of distinct pivots suffice to
force an undetected quadratic times any grade-two column vanishing at
those sites to be identically zero. No feedback/timing hypothesis. -/
theorem three_blind_pivots (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : ∀ i,A i i≠0) {z : Fin s} (bz : b z≠0) (other : gauss (nodes A z)≠0)
    {d x : Fin s→K} (pure : d∈zeroSpace A 2) (off : ∀ i,b i*d i=0)
    (sites : Fin 3→Fin s) (v : Fin 3→Fin s→K) (paid : ∀ i,v i∈treeSpace A 2)
    (dp : ∀ i,d (sites i)≠0) (piv : ∀ i,v i (sites i)≠0)
    (tri : ∀ i j : Fin 3,i<j →v j (sites i)=0) (xmem : x∈treeSpace A 2)
    (xm : ∀ i,x (sites i)=0) : d*x=0 := by
  refine zero_from_coordinate_pivots (blind A b) sites (fun i=>d*v i)
    (rank_blind o width low nz bz other) (fun i=>blind_product o pure off (paid i))
    (fun i=>mul_ne_zero (dp i) (piv i)) ?_ (blind_product o pure off xmem) ?_
  · intro i j lt
    change d (sites i)*v j (sites i)=0
    rw [tri i j lt,mul_zero]
  · intro i
    change d (sites i)*x (sites i)=0
    rw [xm,mul_zero]

end RKResearch.Certified.Graded.MidpointFour
