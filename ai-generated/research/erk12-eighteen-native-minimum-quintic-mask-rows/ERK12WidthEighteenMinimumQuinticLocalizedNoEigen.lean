module
public import ERK12WidthEighteenMinimumLiveHead
public import ERK12WidthEighteenMinimumInvariantAnnihilator
public import ERK12WidthEighteenMinimumAlignedDelayed

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- A true terminal-zero E5 annihilator supported on any single
original clock is zero. On that one block, the entire E6 input
is indistinguishable from E5: its scalar model is constant
there and the head multiplier is only one evaluated scalar.
This permits arbitrary repeated physical unit peers. -/
theorem actual_minimum_quintic_no_localized_terminal_zero
    (ho : HasOrder 12 A b) {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    {r : ℕ} {U : Submodule K (Fin 18→ K)} {w : Fin 18→ K} (Head : MinimumLiveHead A r U w)
    {Lm : Fin 18→ K} (paid : Lm∈zeroAt (annih (treeSpace A 5)) t)
    {a : K} (localized : ∀ i,reflectedClock A i≠a → Lm i=0) :
    Lm=0 := by
  let y := reflectedClock A
  let x : K := 1-a
  have hRow := (mem_zeroAt.mp paid).1
  have toSix : Lm∈annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro v hv
    rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hv
    obtain ⟨_,⟨q,rfl⟩,vF,vSix,rfl⟩ := Submodule.mem_sup.mp hv
    let P := ofFn 7 q
    have eval : coeffEval A 6 q=evalNodes A P := by
      rw [evalNodes_eq_coeffEval A P (Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) q))]
      change coeffEval A 6 q=coeffEval A 6 (toFn 7 (ofFn 7 q))
      rw [toFn_comp_ofFn_eq_id]
    rw [Head.six] at vSix
    obtain ⟨u,uU,Q,_,rel⟩ := HeadFiber.exists_poly vSix
    let repl := P.eval x•(1:Fin 18→ K)+(u+Q.eval x•w)
    have w5 : w∈zeroSpace A 5 := by
      have powers := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) (S:=zeroSpace A 5) r).mp
        Head.five.symm.le
      have rpos := Head.lengthLower
      simpa only [pow_zero,Module.End.one_apply] using powers.2 0 (by omega)
    have repl5 : repl∈treeSpace A 5 := by
      exact (treeSpace A 5).add_mem ((treeSpace A 5).smul_mem _ (one_mem_treeSpace A 5))
        (zeroSpace_le_treeSpace A 5 ((zeroSpace A 5).add_mem (Head.inside uU)
          ((zeroSpace A 5).smul_mem _ w5)))
    have matchRow : row Lm (coeffEval A 6 q+vF)=row Lm repl := by
      rw [row_apply,row_apply,dotProduct,dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      by_cases loc : y i=a
      · have ny : nodes A i=x := by
          change (1:K)-nodes A i=a at loc
          change nodes A i=(1:K)-a
          rw [←loc,sub_sub_cancel]
        rw [eval,rel]
        simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply,ny,repl,Pi.smul_apply,
          Pi.one_apply,smul_eq_mul,mul_one]
      · rw [localized i loc,zero_mul,zero_mul]
    rw [matchRow]
    exact mem_annih.mp hRow _ repl5
  have marked : Lm∈zeroAt (annih (treeSpace A 6)) t :=
    mem_zeroAt.mpr ⟨toSix,(mem_zeroAt.mp paid).2⟩
  rw [←D.measured.backFull,D.hBand 4 (by decide)] at marked
  exact weightedBand_single_clock_eq_zero D.hSites marked localized

#print axioms actual_minimum_quintic_no_localized_terminal_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
