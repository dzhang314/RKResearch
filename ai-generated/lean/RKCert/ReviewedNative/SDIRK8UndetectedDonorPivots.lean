module

public import RKCert.ReviewedNative.SDIRK8SilentQuarticBudget
public import RKCert.ReviewedNative.SDIRK8ForwardTwinReads

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open CubicReads RearRead MidpointFour
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g a c p q r : K}
variable {z u v k : Fin (s+1)}

/-- An ordinary undetected quadratic nonzero on the first three
distinct sites kills the full two-hop clock column. The non-Gaussian
live site may be anywhere; it is not one of the height-one pivots. -/
theorem undetected_kills_two_hops (W : TwinWindow (hop A g) z u v k a c p q r)
    (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ i,A i i=g) {out : Fin (s+1)} (live : b out≠0) (ng : gauss (nodes A out)≠0)
    (off : ∀ i,b i*D2 A i=0) (h0 : shift A g z=0) (hu : shift A g u≠0)
    (hv : shift A g v≠0) (dif : shift A g u≠shift A g v)
    (dz : D2 A z≠0) (du : D2 A u≠0) (dv : D2 A v≠0) :
    D2 A * hop A g (shift A g)=0 := by
  let h:=shift A g
  let h2:=mark A g h-h u • h
  let site : Fin 3→Fin (s+1):=![z,u,v]
  let feat : Fin 3→Fin (s+1)→K:=![1,h,h2]
  have unit : (1:Fin (s+1)→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  have paid1 : h∈treeSpace A 1:=by change shift A g∈_;rw [←first_hop A g];exact hop_tree g unit
  have hh : h∈treeSpace A 2:=treeSpace_mono A (by decide : 1≤2) paid1
  have p2 (j) : h2 j=(h j-h u)*h j:=by change h j*h j-h u*h j=_;ring
  refine three_blind_pivots o width low (fun i=>(hd i).trans_ne nz) live ng
    (monomialStageDefect_mem A 1) off site feat ?_ ?_ ?_ ?_ (hop_tree g paid1) ?_
  · intro i
    fin_cases i
    · exact treeSpace_mono A (by decide : 0≤2) unit
    · exact hh
    · exact (treeSpace A 2).sub_mem (mark_tree g paid1) ((treeSpace A 2).smul_mem _ hh)
  · intro i
    fin_cases i
    · exact dz
    · exact du
    · exact dv
  · intro i
    fin_cases i
    · exact one_ne_zero
    · exact hu
    · exact (p2 v).trans_ne (mul_ne_zero (sub_ne_zero.mpr dif.symm) hv)
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (not_lt_of_ge (by decide) lt).elim
      | exact h0
      | exact (p2 z).trans (by rw [show h z=0 from h0,mul_zero])
      | exact (p2 u).trans (by rw [sub_self,zero_mul])
  · intro i
    fin_cases i
    · exact W.at0 _
    · change hop A g (shift A g) u=0
      rw [W.left,h0,mul_zero]
    · change hop A g (shift A g) v=0
      rw [W.right,h0,mul_zero]

end RKResearch.Certified.Graded.FrontRead
