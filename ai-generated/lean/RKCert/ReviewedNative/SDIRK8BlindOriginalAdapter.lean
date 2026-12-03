module

public import RKCert.ReviewedNative.SDIRK8BlindActualDonorProduct
public import RKCert.ReviewedNative.SDIRK8FourDetectedImpossible

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open GradedPathHeight ShiftedWords Bilateral CubicReads FrontRead RearRead Square
open DonorChart QuadraticPackedRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

def CaseClosed (k : Case) (g z : K) : Prop :=
  let x:=val (X k) g z
  let y:=val (DonorChart.Y k) g z
  ∃ L : ProductFile K,BlindProducts.FileValid L g x y ∧
    ∀ t,rawCheck L g x y t=0 → rawCheck L g x y (2-t)=0 → False

/-- Complete geometric implication for the two remaining original
phase algebras.  The two scalar files remain explicit premises here. -/
theorem eight_of_original_files
    (files : ∀ (k : Case) (g z : K),Point k g z→CaseClosed k g z)
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular) (g : K)
    (nz : g≠0) (hd : ∀ i,A i i=g) : ∃ i,Steps (edgeMatrix A g) b 8 i := by
  by_contra h
  have short:=fun i p=>h ⟨i,p⟩
  have off:=width_ten_no_eight_undetected o w lo g nz hd short
  obtain ⟨F,k,z,_,pt,hx,hy,_,_,_,_,_,_⟩:=physical_donor_specialization o w lo g nz hd short
  obtain ⟨L,ok,exclude⟩:=files k g z pt
  rw [hx,hy] at ok exclude
  obtain ⟨a,d⟩:=true_two_products F o w lo nz hd short off ok
  exact exclude _ a d

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
