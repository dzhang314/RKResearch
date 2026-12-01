module
public import ERK12WidthEighteenMinimumUnitHeadPayment
public import ERK12WidthEighteenMinimumThreeUnitAmplitude

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem literal_pair_sum {v : Fin 18→K} {i j : Fin 18} (ne : i≠j)
    (silent : ∀ k,k≠i→k≠j→v k=0) : (∑ k,v k)=v i+v j := by
  have eq : (∑ k∈({i,j}:Finset (Fin 18)),v k)=∑ k,v k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ away
    exact silent k (fun z=>away (by simp [z])) (fun z=>away (by simp [z]))
  rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton] at eq
  exact eq.symm

/-- The two true moments for a repeated nonuniform living unit
pair. The first is an ordinary rooted pure moment combination;
the second is the actual E5 annihilator h*w paired with the raw
matched evaluation discrepancy. No reduced order or h sign
assumption is used. -/
theorem actual_minimum_nonuniform_unit_repeat_weight
    (strict : ∀ i k,i≤k→ A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t i j : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (ij : i≠j) (peers : minimumLivingUnit A b={i,j,t}) {w : Fin 18→K} (w4 : w∈zeroSpace A 4)
    (wi : w i≠0) (wit : w i≠w t) (wij : w i≠w j) (hi : quadraticSeed A b i≠0) :
    quadraticSeed A b j*b i*(w t-w i)-quadraticSeed A b i*b j*(w t-w j)≠0 := by
  let h := quadraticSeed A b
  let y := reflectedClock A
  have aI : i∈minimumLivingUnit A b := by rw [peers]; simp
  have aJ : j∈minimumLivingUnit A b := by rw [peers]; simp
  obtain ⟨bi,ci⟩ := (minimum_mem_living_unit i).mp aI
  obtain ⟨bj,cj⟩ := (minimum_mem_living_unit j).mp aJ
  have now6 := zeroSpace_mono A (by decide : 4≤6) w4
  have notUnit (k : Fin 18) (ki : k≠i) (kj : k≠j) (kt : k≠t) (bc : b k≠0) : nodes A k≠1 := by
    intro c
    have z := (minimum_mem_living_unit k).mpr ⟨bc,c⟩
    rw [peers] at z
    simpa [ki,kj,kt] using z
  let a := fun k : Fin 18=>b k*(w t-w k)*w k
  have aPay : (∑ k,a k)=0 := by
    let d := w t•w-w*w
    have hd : d∈zeroSpace A 8 := (zeroSpace A 8).sub_mem
      ((zeroSpace A 8).smul_mem _ (zeroSpace_mono A (by decide : 4≤8) w4)) (zeroSpace_mul w4 w4)
    have p : probe A b 0 d=0 := probe_zeroSpace (k:=0) ho (by decide) hd
    change row (fun k=>b k*(nodes A k)^0) d=0 at p
    simp only [pow_zero,mul_one,row_apply,dotProduct] at p
    have eq (k : Fin 18) : b k*d k=a k := by
      change b k*(w t*w k-w k*w k)=b k*(w t-w k)*w k
      ring
    simpa only [eq] using p
  have aKeep (k : Fin 18) (ki : k≠i) (kj : k≠j) : a k=0 := by
    by_cases raw : b k=0
    · simp [a,raw]
    · by_cases kt : k=t
      · simp [a,kt]
      · have z := F.pure_off_unit now6 raw (notUnit k ki kj kt raw)
        simp [a,z]
  rw [literal_pair_sum ij aKeep] at aPay
  have Hpay := actual_minimum_h_times_quartic_annihilates ho w4
  obtain ⟨Q,dQ,fit⟩ := actual_minimum_quintic_annihilator_raw_fit strict ho f6 D F Hpay
  let R := Q.comp (C (1:K)-X)
  have d4 : Q.natDegree≤4 := by
    by_cases z : Q=0
    · simp [z]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt z).mpr dQ)
  have Rdeg : R.natDegree≤4 := by
    apply natDegree_comp_le.trans
    have lin : (C (1:K)-X).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul d4 lin).trans (by decide)
  have bind (k : Fin 18) : R.eval (nodes A k)=Q.eval (y k) := by
    simp only [R,eval_comp,eval_sub,eval_C,eval_X]
    rfl
  have atI : y i=0 := by change 1-nodes A i=0; rw [ci,sub_self]
  have atJ : y j=0 := by change 1-nodes A j=0; rw [cj,sub_self]
  let g := fun k : Fin 18=>h k*(Q.eval (y k)-w k)*w k
  have gPay : (∑ k,g k)=0 := by
    have e := mem_annih.mp Hpay _ ((treeSpace A 5).sub_mem (evalNodes_mem_treeSpace A R (Rdeg.trans (by decide)))
      (zeroSpace_le_treeSpace A 5 (zeroSpace_mono A (by decide : 4≤5) w4)))
    simp only [row_apply,dotProduct,diag_apply,Pi.sub_apply,evalNodes_apply,bind] at e
    have rearr (k : Fin 18) : (h k*w k)*(Q.eval (y k)-w k)=g k := by dsimp [g]; ring
    change (∑ k : Fin 18,(h k*w k)*(Q.eval (y k)-w k))=0 at e
    simpa only [rearr] using e
  have gKeep (k : Fin 18) (ki : k≠i) (kj : k≠j) : g k=0 := by
    by_cases raw : b k=0
    · by_cases k0 : k=0
      · have w0 : w 0=0 := origin_zeroSpace strict 4 w4
        simp [g,k0,w0]
      · have e := fit k k0 raw
        change h k*w k=Q.eval (y k)*h k at e
        change h k*(Q.eval (y k)-w k)*w k=0
        rw [mul_sub,mul_comm (h k) (Q.eval (y k)),←e,sub_self,zero_mul]
    · by_cases kt : k=t
      · simp [g,kt,h,D.hTerminalZero]
      · have z := F.pure_off_unit now6 raw (notUnit k ki kj kt raw)
        simp [g,z]
  rw [literal_pair_sum ij gKeep] at gPay
  change h i*(Q.eval (y i)-w i)*w i+h j*(Q.eval (y j)-w j)*w j=0 at gPay
  rw [atI,atJ] at gPay
  exact nonuniform_unit_repeat_mass _ _ _ _ _ _ _ _ bi hi wi wit wij aPay gPay

#print axioms actual_minimum_nonuniform_unit_repeat_weight

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
