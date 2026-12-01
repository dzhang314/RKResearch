module
public import ERK12WidthEighteenMinimumNonuniformThreeUnitInput
public import ERK12WidthEighteenMinimumThreeUnitAmplitude
public import ERK12WidthEighteenRealLobattoOmittedPrimitive

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

private theorem scaled_lobatto_primitive_nonzero {P : ℝ[X]} {S : Finset ℝ}
    (notZero : P≠0) (shape : P=C P.leadingCoeff*nodalHull S)
    (size : S.card=4) (mark : ∀ x∈S,x=0∨originalLobattoClockD x=0)
    {a : ℝ} (root : a=1∨originalLobattoClockD a=0) (absent : a∉S) :
    (primitive (X*P)).eval a≠0 := by
  have scale : X*P=P.leadingCoeff•(X*nodalHull S) := calc
    X*P=X*(C P.leadingCoeff*nodalHull S) := congrArg (X*·) shape
    _=_ := by rw [smul_eq_C_mul]; ac_rfl
  rw [scale,map_smul,eval_smul,smul_eq_mul]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr notZero)
    (real_lobatto_forward_omitted_primitive S a size mark root absent)

/-- The first literal nonzero corrected input forces a primitive
read at an omitted Lobatto abscissa. If this occurs at the second
unit peer, the two prior/current strict outputs jointly force
the unit primitive to vanish (the two actual amplitudes differ). -/
theorem actual_minimum_nonuniform_lobatto_paid_pivot_false
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t p q : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    (pq : p < q) (qt : q < t) (peers : minimumLivingUnit A b={p,q,t})
    {u : Fin 18→ℝ} (u5 : u∈zeroSpace A 5) (ut : u t≠0) (different : u p≠u q)
    (P : ℝ[X]) (pn : P≠0) (pd : P.natDegree≤4)
    (S : Finset ℝ) (size : S.card=4) (shape : P=C P.leadingCoeff*nodalHull S)
    (labels : ∀ a∈S,a=0∨originalLobattoClockD a=0)
    {v : Fin 18→ℝ} (paid : v-evalNodes A (X*P)∈zeroSpace A 5) (raw : ∀ i,b i=0→v i=0)
    (atP : v p=0) (reads : ∀ i,b i≠0→nodes A i≠1→v i=nodes A i*P.eval (nodes A i)) :
    False := by
  let R := minimumLivingOffUnit A b
  have pI : p∈minimumLivingUnit A b := by rw [peers]; simp
  have qI : q∈minimumLivingUnit A b := by rw [peers]; simp
  obtain ⟨bp,cp⟩ := (minimum_mem_living_unit p).mp pI
  obtain ⟨bq,cq⟩ := (minimum_mem_living_unit q).mp qI
  have three : (minimumLivingUnit A b).card=3 := by
    rw [peers]
    simp [ne_of_lt pq,ne_of_lt qt,ne_of_lt (pq.trans qt)]
  obtain ⟨b0,origin,six,inj⟩ := actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three
  have c0 := minimum_strict_origin_clock_zero strict
  let T := (R.erase 0).image (nodes A)
  have room : T.card=5 := by
    change ((R.erase 0).image (nodes A)).card=5
    rw [Finset.card_image_of_injOn (Set.InjOn.mono
      (show ↑(R.erase 0)⊆(↑R:Set (Fin 18)) from fun _ h=>(Finset.mem_erase.mp h).2) inj),
      Finset.card_erase_of_mem (show (0:Fin 18)∈R from origin),show R.card=6 from six]
  have existsOutside : ∃ a∈T,a∉S := by
    by_contra! all
    have r := Finset.card_le_card (show T⊆S from all)
    omega
  obtain ⟨a,aT,out⟩ := existsOutside
  obtain ⟨j,jT,ja⟩ := Finset.mem_image.mp aT
  obtain ⟨j0,jR⟩ := Finset.mem_erase.mp jT
  obtain ⟨jb,jc⟩ := (minimum_mem_living_off_unit j).mp jR
  have jnz : nodes A j≠0 := fun e=>j0 (inj jR origin (e.trans c0.symm))
  have atJ : P.eval (nodes A j)≠0 := by
    have absent : nodes A j∉S := fun e=>out (ja ▸ e)
    have nz : (nodalHull S).eval (nodes A j)≠0 := by
      rw [nodalHull,eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro x hx
      have gap : nodes A j≠x := fun h=>absent (h.symm ▸ hx)
      simpa only [eval_sub,eval_X,eval_C] using sub_ne_zero.mpr gap
    rw [shape,eval_mul,eval_C]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr pn) nz
  have jread : v j≠0 := by rw [reads j jb jc]; exact mul_ne_zero jnz atJ
  have jtime : j < t := lt_of_le_of_ne (le_of_not_gt (fun over=>jb (last.after j over)))
    (fun e=>jc (e.symm ▸ D.terminalUnit))
  let W := Finset.univ.filter (fun i=>v i≠0)
  have jW : j∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,jread⟩
  let i := W.min' ⟨j,jW⟩
  have iW : i∈W := Finset.min'_mem W ⟨j,jW⟩
  have alive : v i≠0 := (Finset.mem_filter.mp iW).2
  have iLt : i < t := (Finset.min'_le W j jW).trans_lt jtime
  have clearBefore (k : Fin 18) (ki : k < i) : v k=0 := by
    by_contra no
    have kW : k∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
    exact (not_lt_of_ge (Finset.min'_le W k kW)) ki
  have bi : b i≠0 := fun e=>alive (raw i e)
  have zeroI : mat A v i=0 := causal_mat strict i v clearBefore
  have P5 : (X*P).natDegree≤5 := natDegree_mul_le_of_le (by simp : (X:ℝ[X]).natDegree≤1) pd
  let J := primitive (X*P)
  let g := mat A v-evalNodes A J
  have g6 : g∈zeroSpace A 6 := by
    have witness := (zeroSpace A 6).add_mem (mat_zeroSpace_charZero A 5 paid)
      (primitive_defect A (X*P) P5)
    rw [map_sub,sub_add_sub_cancel] at witness
    exact witness
  by_cases ci : nodes A i=1
  · have iU := (minimum_mem_living_unit i).mpr ⟨bi,ci⟩
    rw [peers] at iU
    have atQ : i=q := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at iU
      rcases iU with z|z|z
      · exact (alive (z.symm ▸ atP)).elim
      · exact z
      · exact ((ne_of_lt iLt) z).elim
    have zeroP : mat A v p=0 := by
      apply causal_mat strict p v
      intro k kp
      exact clearBefore k (kp.trans (atQ.symm ▸ pq))
    obtain ⟨l,rel⟩ := actual_minimum_visible_pure_living_proportional last F u5 ut g6
    have e₁ := rel p bp
    have e₂ := rel q bq
    change mat A v p-J.eval (nodes A p)=l*u p at e₁
    change mat A v q-J.eval (nodes A q)=l*u q at e₂
    rw [zeroP,cp,zero_sub] at e₁
    rw [←atQ,zeroI,ci,zero_sub,atQ] at e₂
    have prod : l*(u p-u q)=0 := by rw [mul_sub,←e₁,←e₂,sub_self]
    have lz : l=0 := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr different)
    have good : (1:ℝ)∉S := by
      intro yes
      rcases labels 1 yes with first|rest
      · exact one_ne_zero first
      · norm_num [originalLobattoClockD] at rest
    apply scaled_lobatto_primitive_nonzero pn shape size labels (Or.inl rfl) good
    change J.eval 1=0
    rwa [lz,zero_mul,neg_eq_zero] at e₁
  · have i0 : i≠0 := by
      intro e
      have x := reads i bi ci
      rw [e,c0,zero_mul] at x
      exact alive (e.symm ▸ x)
    have it := (minimum_mem_living_off_unit i).mpr ⟨bi,ci⟩
    have label := (actual_minimum_three_unit_lobatto_grid strict ho f6 last D F three).1 i it i0
    have absent : nodes A i∉S := by
      intro x
      apply alive
      rw [reads i bi ci,shape,eval_mul,nodalHull_eval_of_mem x,mul_zero,mul_zero]
    apply scaled_lobatto_primitive_nonzero pn shape size labels (Or.inr label) absent
    have e := F.pure_off_unit g6 bi ci
    change mat A v i-J.eval (nodes A i)=0 at e
    rwa [zeroI,zero_sub,neg_eq_zero] at e

#print axioms actual_minimum_nonuniform_lobatto_paid_pivot_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
