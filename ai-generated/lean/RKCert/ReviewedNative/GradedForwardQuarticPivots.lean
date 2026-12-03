module

public import RKCert.ReviewedNative.GradedForwardQuarticColumn
public import RKCert.ReviewedNative.GradedSignedRearWindow

@[expose] public section
/-! Any closed selected prefix carries physical grade-two coordinate
pivots forward under the actual Volterra operator. This statement is
about the ordinary stage space, not the signed row annihilator. -/
namespace RKResearch.Certified.Graded.FrontRead
open RearRead CubicReads
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def Closed {n : ℕ} (A : Matrix I I K) (g : K) (site : Fin n→I) :=
  ∀ (i : Fin n) (w : I→K),Before site i w → hop A g w (site i)=0

theorem prefix_pivot {n : ℕ} {A : Matrix I I K} {g : K} {site : Fin n→I}
    (closed : Closed A g site) (i : Fin n) {x : I→K} (z : Before site i x) :
    volterra A x (site i)= -(g^2)*x (site i) := by
  have m:=closed i x z
  have m2:=closed i (hop A g x) (fun j p=>closed j x (fun k q=>z k (lt_trans q p)))
  have mh:=closed i (mark A g x) (fun j q=>by change shift A g (site j)*x (site j)=0;rw [z j q,mul_zero])
  rw [shifted_volterra A g]
  change shift A g (site i)*hop A g x (site i)-hop A g (mark A g x) (site i)-
    hop A g (hop A g x) (site i)-(2*g)*hop A g x (site i)-g^2*x (site i)=_
  rw [m,m2,mh]
  ring

theorem window_closed {A : Matrix I I K} {g a c p q r : K} {z u v k : I}
    (W : TwinWindow (hop A g) z u v k a c p q r) : Closed A g (twinSites z u v k) := by
  intro i w h
  fin_cases i
  · exact W.at0 w
  · change hop A g w u=0
    rw [W.left,show w z=0 from h 0 (by decide),mul_zero]
  · change hop A g w v=0
    rw [W.right,show w z=0 from h 0 (by decide),mul_zero]
  · change hop A g w k=0
    rw [W.fourth,show w z=0 from h 0 (by decide),show w u=0 from h 1 (by decide),
      show w v=0 from h 2 (by decide)]
    ring

theorem detect_four {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (g : K) (nz : g≠0)
    (hd : ∀ i,A i i=g) {site : Fin 4→Fin s} (closed : Closed A g site)
    (v : Fin 4→Fin s→K) (paid : ∀ j,v j∈treeSpace A 2) (piv : ∀ j,v j (site j)≠0)
    (tri : ∀ j,Before site j (v j)) {z : Fin s→K} (zm : z∈zeroSpace A 4)
    (zeros : ∀ j,z (site j)=0) : z=0 := by
  have rank:=quartic_image_of_ten o width low (fun i=>(hd i).trans_ne nz)
  apply zero_from_coordinate_pivots (zeroSpace A 4) site (fun i=>volterra A (v i))
    rank.2.2.le (fun j=>volterra_treeSpace o 2 (by decide) (paid j)) _ _ zm zeros
  · intro j
    rw [prefix_pivot closed j (tri j)]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ nz)) (piv j)
  · intro i j lt
    rw [prefix_pivot closed i (fun k p=>tri j k (lt_trans p lt)),tri j i lt,mul_zero]

end RKResearch.Certified.Graded.FrontRead
