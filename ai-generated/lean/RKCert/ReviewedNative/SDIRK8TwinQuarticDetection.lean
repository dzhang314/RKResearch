module

public import RKCert.ReviewedNative.SDIRK8ForwardTwinReads

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open RearRead CubicReads
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g a c p q r : K}
variable {z u v k : Fin (s+1)}

/-- Any genuine grade-four defect is detected on the four literal
closed sites, regardless of all individual output weights. -/
theorem twin_quartic_detect (W : TwinWindow (hop A g) z u v k a c p q r)
    (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ j,A j j=g) (h0 : shift A g z=0) (hu : shift A g u≠0) (hv : shift A g v≠0)
    (dif : shift A g u≠shift A g v) (feed : q≠0 ∨ r≠0)
    {f : Fin (s+1)→K} (pure : f∈zeroSpace A 4) (zeros : ∀ j,f (twinSites z u v k j)=0) : f=0 := by
  let h:=shift A g
  let M:=hop A g
  let H:=mark A g
  let p2:=H h-h u • h
  let V : Fin 4→Fin (s+1)→K:=![1,h,p2,M h]
  let site:=twinSites z u v k
  have one : (1:Fin (s+1)→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  have first : h∈treeSpace A 1:=by
    change shift A g∈_
    rw [←first_hop A g]
    exact hop_tree g one
  have lift : h∈treeSpace A 2:=treeSpace_mono A (by decide : 1≤2) first
  have paid (j : Fin 4) : V j∈treeSpace A 2:=by
    fin_cases j
    · exact treeSpace_mono A (by decide : 0≤2) one
    · exact lift
    · exact (treeSpace A 2).sub_mem (mark_tree g first) ((treeSpace A 2).smul_mem _ lift)
    · exact hop_tree g first
  have z0 : h z=0:=h0
  have mz : M h z=0:=W.at0 _
  have mu : M h u=0:=by rw [W.left,z0,mul_zero]
  have mv : M h v=0:=by rw [W.right,z0,mul_zero]
  have pv (i : Fin (s+1)) : p2 i=(h i-h u)*h i:=by
    change h i*h i-h u*h i=_
    ring
  have pu : p2 u=0:=by rw [pv,sub_self,zero_mul]
  have pz : p2 z=0:=by rw [pv,z0,mul_zero]
  have non:=twin_reads W h0 hu hv dif feed (by norm_num)
    (recenter A g (physical_identities o width low g nz hd).2)
  have piv (j : Fin 4) : V j (site j)≠0:=by
    fin_cases j
    · exact one_ne_zero
    · exact hu
    · exact (pv v).trans_ne (mul_ne_zero (sub_ne_zero.mpr dif.symm) hv)
    · exact non.1
  have tri (j : Fin 4) : Before site j (V j):=by
    intro i lt
    fin_cases j <;> fin_cases i <;> first
      | exact (not_lt_of_ge (by decide) lt).elim
      | exact z0
      | exact pz
      | exact pu
      | exact mz
      | exact mu
      | exact mv
  exact detect_four o width low g nz hd (window_closed W) V paid piv tri pure zeros

end RKResearch.Certified.Graded.FrontRead
