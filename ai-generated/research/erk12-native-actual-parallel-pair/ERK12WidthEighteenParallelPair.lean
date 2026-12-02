module

public import ERKLastTwoPairImage
public import RKClockEigenDrops
public import ERK12WidthEighteenNonalignedClockFibers
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # Two paid parallel retained rows cannot survive exact width-eighteen pairing -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem point_same (i : Fin 16) : coordinate (K:=K) i i=1 := by
  classical
  simp [coordinate]

omit [CharZero K] in
private theorem point_off {i j : Fin 16} (h : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,h]

/-- Once two folded live stages of one clock have their mass-balanced
column paid through grade eight, the actual measured clock steps and the
grade-twelve product budget rule out the whole pair chart. No eigenrow
condition is imposed on the first seed, and the original weights at the
two later copies need not be individually nonzero. -/
theorem actual_minimum_paid_parallel_pair_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (x z i j : Fin 16) (ij : i≠j)
    (hx : nodes A (pairLast 16)=nodes A (pairIn x))
    (hz : nodes A (pairPenult 16)=nodes A (pairIn z))
    (shape : annih (treeSpace A 9) =
      K ∙ terminalPairContrast (pairLast 16) x ⊔ K ∙ terminalPairContrast (pairPenult 16) z)
    (same : nodes A (pairIn i)=nodes A (pairIn j))
    (bi : terminalPairFold x z b i≠0)
    (bj : terminalPairFold x z b j≠0)
    (paid : terminalPairCopy x z
      (terminalPairFold x z b j • coordinate i-terminalPairFold x z b i • coordinate j)
      ∈treeSpace A 8) : False := by
  let w := terminalPairFold x z b
  let v : Fin 16 → K := w j • coordinate i - w i • coordinate j
  let u := terminalPairCopy x z v
  let c := nodes A
  have eig : diag (prefixRestrict (pairPrefixBound 16) c) v=c (pairIn i) • v := by
    funext k
    simp only [diag_apply,prefixRestrict_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : k=i
    · subst k
      rfl
    · by_cases hj : k=j
      · subst k
        change nodes A (pairIn j) * v j = nodes A (pairIn i) * v j
        rw [same]
      · simp only [v, Pi.sub_apply,Pi.smul_apply,smul_eq_mul, point_off hi,point_off hj,
          mul_zero,sub_self]
  have originalEig : diag c u=c (pairIn i) • u :=
    terminalPairCopy_clock_eigen x z c hx hz v _ eig
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have r6 : WidthTreeRank A 6=13 := by
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have oneStep (g : ℕ) : (treeSpace A g).map (diag c)≤treeSpace A (g+1) :=
    Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A g)
  have escape8 : ¬(treeSpace A 8).map (diag c)≤treeSpace A 8 := by
    intro h
    have e : treeSpace A 9=treeSpace A 8 := T.nine.trans (sup_eq_left.mpr h)
    have r : WidthTreeRank A 9=WidthTreeRank A 8 := congrArg (fun S : Submodule K (Fin 18 → K) => finrank K S) e
    rw [T.rankNine,T.rankEight] at r
    omega
  have escape7 : ¬(treeSpace A 7).map (diag c)≤treeSpace A 7 := by
    intro h
    have e : treeSpace A 8=treeSpace A 7 := T.eight.trans (sup_eq_left.mpr h)
    have r : WidthTreeRank A 8=WidthTreeRank A 7 := congrArg (fun S : Submodule K (Fin 18 → K) => finrank K S) e
    rw [T.rankEight,T.rankSeven] at r
    omega
  have rank8 : finrank K (treeSpace A 8)=finrank K (treeSpace A 7)+1 := by
    change WidthTreeRank A 8=WidthTreeRank A 7+1
    rw [T.rankEight,T.rankSeven]
  have rank7 : finrank K (treeSpace A 7)=finrank K (treeSpace A 6)+1 := by
    change WidthTreeRank A 7=WidthTreeRank A 6+1
    rw [T.rankSeven,r6]
  have u7 : u∈treeSpace A 7 := clock_eigen_drops_one_rank
    (treeSpace_mono A (by decide)) (oneStep 7) rank8 escape8 paid originalEig
  have u6 : u∈treeSpace A 6 := clock_eigen_drops_one_rank
    (treeSpace_mono A (by decide)) (oneStep 6) rank7 escape7 u7 originalEig
  have dual (f : Fin 18 → K) (hf : f∈zeroSpace A 5) : f (pairIn i)=f (pairIn j) := by
    have e := probe_zeroSpace (k:=0) ho (by decide : 0+(5+6)+1≤12)
      (zeroSpace_mul_treeSpace ho (by decide : 6+1≤12) hf u6)
    have h : row b (u*f)=0 := by
      have h := LinearMap.mem_ker.mp e
      simpa only [mul_comm u f,probe,pow_zero,mul_one] using h
    have keep : prefixRestrict (pairPrefixBound 16) (u*f) =
        v*prefixRestrict (pairPrefixBound 16) f := by
      funext k
      simp only [prefixRestrict_apply,Pi.mul_apply,u,terminalPairCopy_left]
    have f9 := treeSpace_mono A (by decide : 5≤9) (zeroSpace_le_treeSpace A 5 hf)
    have pe (l : Fin 16) :
        row w ((coordinate l)*prefixRestrict (pairPrefixBound 16) f) =
          w l*f (pairIn l) := by
      rw [mul_comm]
      change row w (diag (prefixRestrict (pairPrefixBound 16) f) (coordinate l))=_
      rw [←row_diag,row_coordinate,diag_apply,prefixRestrict_apply,mul_comm]
    have r := terminalPairFold_error x z b (u*f)
    obtain ⟨ex,ez⟩ := (terminalPairShape_iff shape f).mp f9
    have ux : u (pairLast 16)=u (pairIn x) := by simp only [u,terminalPairCopy_last,terminalPairCopy_left]
    have uz : u (pairPenult 16)=u (pairIn z) := by simp only [u,terminalPairCopy_penult,terminalPairCopy_left]
    simp only [Pi.mul_apply,ex,ez,ux,uz,sub_self,mul_zero,zero_add] at r
    have rr := (sub_eq_zero.mp r).symm.trans h
    rw [keep] at rr
    change row w ((w j • coordinate i-w i • coordinate j)*
      prefixRestrict (pairPrefixBound 16) f)=0 at rr
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,pe,pe] at rr
    have z : w i*w j*(f (pairIn i)-f (pairIn j))=0 := by linear_combination rr
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero bi bj))
  have low (u : Fin 18 → K) (hu : u∈treeSpace A 5) : u (pairIn i)=u (pairIn j) := by
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hu
    obtain ⟨_,⟨a,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp hu
    have poly : coeffEval A 5 a (pairIn i)=coeffEval A 5 a (pairIn j) := by
      simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,same]
    simp only [Pi.add_apply,poly,dual f hf]
  let e := terminalPairCopy x z (coordinate (K:=K) i)
  have e9 : e∈treeSpace A 9 := (terminalPairShape_iff shape _).mpr ⟨by
    simp only [e,terminalPairCopy_last,terminalPairCopy_left],by
    simp only [e,terminalPairCopy_penult,terminalPairCopy_left]⟩
  obtain ⟨d,hd,read⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift
    strict ho f6 nonaligned (c (pairIn i)) e9
  have r := (read (pairIn i) rfl).symm.trans ((low d hd).trans (read (pairIn j) same.symm))
  simp only [e,terminalPairCopy_left,point_same,point_off ij.symm] at r
  exact one_ne_zero r

#print axioms actual_minimum_paid_parallel_pair_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
