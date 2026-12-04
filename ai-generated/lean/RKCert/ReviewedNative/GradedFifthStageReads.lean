module

public import RKCert.ReviewedNative.GradedFiveStageRestriction

@[expose] public section

namespace RKResearch.Certified.Graded.CausalFour
open scoped Matrix
variable {I K : Type*} [Fintype I] [Field K] {M : (I→K)→ₗ[K](I→K)} {p : Fin 10→I}

theorem Chain.prefix_dead (T : Chain M p) (z : I→K) {i j : Fin 5} (h : i≤j) :
    T.prefixMatrix z i j=0:=by
  have q : T.edge (firstFive p i) (firstFive p j)=0:=by
    by_contra nz
    have b:=T.prior (Fin.castAdd 5 i) (Fin.castAdd 5 j) nz
    exact (not_lt_of_ge h) b
  simp only [Chain.prefixMatrix,Matrix.of_apply,q,zero_mul,zero_div]

theorem Chain.fifth_sample (T : Chain M p) (z : I→K) (live : ∀j,z (firstFive p j)≠0) (v : I→K) :
    sampleFive p z (M v) 4=T.prefixMatrix z 4 0*sampleFive p z v 0+
      T.prefixMatrix z 4 1*sampleFive p z v 1+T.prefixMatrix z 4 2*sampleFive p z v 2+
      T.prefixMatrix z 4 3*sampleFive p z v 3:=by
  rw [T.normalized_step z live]
  change (∑j:Fin 5,T.prefixMatrix z 4 j*sampleFive p z v j)=_
  rw [Fin.sum_univ_five,T.prefix_dead z (le_refl (4:Fin 5)),zero_mul,add_zero]

end RKResearch.Certified.Graded.CausalFour
