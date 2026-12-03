module

public import RKCert.ReviewedNative.GradedCoordinatePivots
public import RKCert.ReviewedNative.GradedSignedVolterraRows

@[expose] public section
/-! A closed original prefix in the *signed* direction preserves
literal coordinate pivots under the true signed Volterra operator. -/
namespace RKResearch.Certified.Graded.RearRead
open Module
variable {I K : Type*} [Fintype I] [Field K]

theorem shifted_volterra (A : Matrix I I K) (g : K) (x : I→K) :
    reverseVolterra A x=
      reverseMark A g (reverseStep A g x)-reverseStep A g (reverseMark A g x)-
      reverseStep A g (reverseStep A g x)-(2*g) • reverseStep A g x-g^2 • x := by
  have sm (v : I→K) : reverseStep A 0 v=reverseStep A g v+g • v := by
    ext i
    simp only [step_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have sh (v : I→K) : reverseMark A 0 v=reverseMark A g v+g • v := by
    ext i
    simp only [mark_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [reverseVolterra,LinearMap.sub_apply,LinearMap.comp_apply,sh,sm,map_add,map_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def Before {n : ℕ} (site : Fin n→I) (i : Fin n) (v : I→K) : Prop :=
  ∀ (j : Fin n), (j < i) → v (site j)=0

def ClosedPrefix {n : ℕ} (A : Matrix I I K) (g : K) (site : Fin n→I) :=
  ∀ (i : Fin n) (v : I→K),Before site i v → reverseStep A g v (site i)=0

theorem volterra_pivot {n : ℕ} {site : Fin n→I} {A : Matrix I I K} {g : K}
    (closed : ClosedPrefix A g site) (i : Fin n) {v : I→K} (z : Before site i v) :
    reverseVolterra A v (site i) = -(g^2)*v (site i) := by
  have m:=closed i v z
  have m2:=closed i (reverseStep A g v) (fun j p=>closed j v (fun k q=>z k (lt_trans q p)))
  have mh:=closed i (reverseMark A g v) (fun j q=>by rw [mark_at,z j q,mul_zero])
  rw [shifted_volterra A g]
  change (1-g-nodes A (site i))*reverseStep A g v (site i)-reverseStep A g (reverseMark A g v) (site i)-
    reverseStep A g (reverseStep A g v) (site i)-(2*g)*reverseStep A g v (site i)-g^2*v (site i)=_
  rw [m,m2,mh]
  ring

theorem detect_signed_four {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (g : K) (nz : g≠0)
    (hd : ∀ i,A i i=g) {site : Fin 4→Fin s} (closed : ClosedPrefix A g site)
    (v : Fin 4→Fin s→K) (paid : ∀ j,cleanTest A 5 (v j)) (piv : ∀ j,v j (site j)≠0)
    (tri : ∀ j,Before site j (v j)) {z : Fin s→K} (zm : z∈silentRows A 3)
    (zeros : ∀ j,z (site j)=0) : z=0 := by
  apply zero_from_coordinate_pivots (silentRows A 3) site (fun i=>reverseVolterra A (v i))
    (rank_eight_silent o width low (fun i=>(hd i).trans_ne nz)).2.2.2
    (fun j=>clean_volterra o (by decide) (paid j)) _ _ zm zeros
  · intro j
    rw [volterra_pivot closed j (tri j)]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ nz)) (piv j)
  · intro i j lt
    rw [volterra_pivot closed i (fun k p=>tri j k (lt_trans p lt)),tri j i lt,mul_zero]

end RKResearch.Certified.Graded.RearRead
