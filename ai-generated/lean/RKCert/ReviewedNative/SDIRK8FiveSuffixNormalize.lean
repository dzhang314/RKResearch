module

public import RKCert.ReviewedNative.SDIRK8FiveSuffixScaledReads

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open GradedPathHeight GradedPathHeight.Words ShiftedWords CubicReads FiveSiteCardinal
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K} {D : Profile (edgeMatrix A g) b 7}

/-- Five calibrated ordinary masses and three signed moments suffice to read
the five original signed-to-ordinary ratios, without reconstructing any tap
of a conjugated or normalized reverse tableau. -/
theorem normalize_suffix (o : HasOrder 8 A b) (w : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (tail : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (tail j))
    (y nu r : Fin 5→K) (sites : ∀ i,1-nodes A (tail i)=y i) (distinct : Function.Injective y)
    (live : ∀ i,nu i≠0) (moms : ∀ k,k≤4→moment nu y k=FivePrefix.M g k)
    (orth : ∀ k,k≤2→moment (fun i=>nu i*r i) y k=0)
    (known : r 0=g^2 ∧ r 1=firstQuadratic g (y 1)) :
    suffixMass A g b tail=nu ∧ ∀ i,signedSecond A b (tail i)=b (tail i)*r i := by
  obtain ⟨a,c⟩:=true_suffix_vector_moments o w low nz hd tail sing
  have sy : (fun i=>1-nodes A (tail i))=y:=funext sites
  rw [sy] at a c
  have val:=same_first_five distinct (fun k lim=>(a k lim).trans (moms k lim).symm)
  obtain ⟨h0,h1⟩:=true_suffix_signed_heads o w low nz hd tail sing
  rw [sites] at h1
  have fix {i : Fin 5} (eq : signedSecond A b (tail i)=r i * b (tail i)) :
      suffixMass A g (signedSecond A b) tail i=nu i*r i := by
    rw [←val]
    simp only [suffixMass,eq]
    ring
  have both:=same_last_three distinct (fun k lim=>(c k lim).trans (orth k lim).symm)
    (fix (by rw [known.1,h0])) (fix (by rw [known.2,h1]))
  refine ⟨val,fun i=>?_⟩
  have m:=congrFun both i
  change 40320*(signedSecond A b (tail i)*suffixTriple A g (tail i))=nu i*r i at m
  have R : 40320*(b (tail i)*suffixTriple A g (tail i))=nu i:=congrFun val i
  have V : suffixTriple A g (tail i)≠0:=by intro vanish;exact live i (by rw [←R,vanish,mul_zero,mul_zero])
  apply mul_right_cancel₀ V
  apply mul_left_cancel₀ (by norm_num : (40320:K)≠0)
  linear_combination m-r i*R

end RKResearch.Certified.Graded.RearRead
