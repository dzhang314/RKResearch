module

public import RKCert.ReviewedNative.SDIRK8BlindFile7Closed

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open GradedPathHeight ShiftedWords Bilateral CubicReads FrontRead RearRead Square DonorChart QuadraticPackedRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- The two roots of the degree-seven phase's clock quadratic were not
separated.  If there is no eight-edge route to an actual nonzero weight,
only a point of the degree-twenty-eight phase may remain. -/
theorem short_has_twenty_eight_point
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular) (g : K)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    ∃ z,Point .twentyEight g z := by
  have off:=width_ten_no_eight_undetected o w lo g nz hd short
  obtain ⟨F,k,z,_,pt,hx,hy,_,_,_,_,_,_⟩:=physical_donor_specialization o w lo g nz hd short
  cases k with
  | seven=>
    obtain ⟨L,ok,exclude⟩:=BlindFile7.closes g z pt
    rw [hx,hy] at ok exclude
    obtain ⟨a,b⟩:=true_two_products F o w lo nz hd short off ok
    exact False.elim (exclude _ a b)
  | twentyEight=>exact ⟨z,pt⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
