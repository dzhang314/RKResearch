module
public import RKCert.ReviewedNative.ERK11NewtonNativeSupport

@[expose] public section

/-! # Both one-detector cases reweight to an impossible actual prefix -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse WeightedNative
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b u ℓ : Fin 16→K} {L m : ℕ}

abbrev detectorTerminal (L : ℕ) (cap : L≤5) := detectorIndex L cap (Fin.last L)

set_option maxHeartbeats 2000000 in
/-- The actual weighted row kills the commutator in its precise grade.
Once the one-clock words force the reciprocal shifts, the sole remaining
coefficient is the nonzero physical clock gap. -/
theorem NativeNewtonFrame.interior_reads_zero (N : NativeNewtonFrame A b L ℓ 0 u)
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) (uh : u∈treeSpace A 5)
    (paid : m+L=5) (dom : (L=5 ∨ (0:Fin 16→K) (Fin.last 15)≠0) ∨ 1≤m)
    (nz : ∀ j,j<L → N.a j≠0)
    (forced : ∀ j,j<L → ((m+(L-j):ℕ):K)*N.a j=1) :
    ∀ k,1≤k → k<L → N.γ m k=0 := by
  have readA (j : ℕ) : tap A b m (mat A (N.v j))=N.a j*N.γ m (j+1) := by
    rw [←tap_succ,show m+1=m+1 from rfl,N.read ha m dom 1 j]
    rfl
  have readY (j : ℕ) (jL : j<L) : tap A b m (Ymap A (N.v j))=
      physicalY A (10+j)*N.γ m j+N.γ m (j+1) := by
    rw [N.Yshift j jL,map_add,map_smul,smul_eq_mul]
  have yaux (j : ℕ) : N.e j*tap A b m (Ymap A (endCoord K))=0 := by
    rcases dom with pure | pos
    · rw [N.noExtra pure,zero_mul]
    · rw [endCoord_Y,map_smul,endCoord_tap_zero ha pos,smul_zero,mul_zero]
  intro k kp kl
  let j := k-1
  have jk : j+1=k := by dsimp [j];omega
  have jlt : j<L := by omega
  have jnext : j+1<L := by omega
  let y (i : ℕ) := physicalY A (10+i)
  let a := N.a
  let γ := N.γ m
  have coeff : a (j+1)-a j-a j*a (j+1)=0 := by
    have p := forced j jlt
    have q := forced (j+1) jnext
    have e : ((m+(L-j):ℕ):K)=((m+(L-(j+1)):ℕ):K)+1 := by
      rw [show m+(L-j)=m+(L-(j+1))+1 by omega,Nat.cast_add,Nat.cast_one]
    rw [e] at p
    change a (j+1)-a j-a j*a (j+1)=0
    change (((m+(L-(j+1)):ℕ):K)+1)*a j=1 at p
    change ((m+(L-(j+1)):ℕ):K)*a (j+1)=1 at q
    linear_combination a j*q-a (j+1)*p
  have AY : tap A b m (mat A (Ymap A (N.v j)))=
      y j*a j*γ (j+1)+a (j+1)*γ (j+2) := by
    rw [N.Yshift j jlt,map_add,map_smul,map_add,map_smul,smul_eq_mul,readA,readA]
    dsimp only [y,a,γ]
    ring
  have YA : tap A b m (Ymap A (mat A (N.v j)))=
      a j*(y (j+1)*γ (j+1)+γ (j+2)) := by
    simp only [N.Ashift j,map_add,map_smul,smul_eq_mul,readY (j+1) jnext,yaux j,add_zero]
    rfl
  have AA : tap A b m (mat A (mat A (N.v j)))=a j*a (j+1)*γ (j+2) := by
    simp only [N.Ashift j,map_add,map_smul,smul_eq_mul,readA (j+1),endCoord_mat_zero ha,map_zero,mul_zero,add_zero]
    exact (mul_assoc _ _ _).symm
  have clean := tap_clock_commutator ho (k:=m) (N.paid uh (by omega : j≤L)) (by omega)
  rw [clockCommutator,map_sub,map_sub,AY,YA,AA] at clean
  have z : a j*(y j-y (j+1))*γ (j+1)=0 := by
    linear_combination clean-γ (j+2)*coeff
  have diff : y j-y (j+1)≠0 := sub_ne_zero.mpr (fun eq=>by
    have e := N.distinct j (j+1) (by omega) (by omega) eq
    omega)
  have v := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (nz j jlt) diff)
  rwa [jk] at v

omit [CharZero K] in
private lemma row_add_left (p q v : Fin 16→K) : row (p+q) v=row p v+row q v := by
  simp only [row_apply,add_dotProduct]

omit [CharZero K] in
private lemma row_smul_left (p v : Fin 16→K) (a : K) : row (a•p) v=a*row p v := by
  simp only [row_apply,smul_dotProduct,smul_eq_mul]

set_option maxHeartbeats 3500000 in
/-- The two one-detector alternatives are both impossible. A stopped
chain gives a too-short actual next tap. A live chain gives an exact
row reweighting which kills the whole tail after the first site. -/
theorem native_single_detector_false
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    (lo : 4≤L) (hi : L≤5) (hShift : m+L=5) (chart : NativeClockChart A b L ℓ 0)
    (supp : ∀ i : Fin 16,10+L+1 ≤ i.val → ℓ i=0)
    (endEquation :
      ℓ (detectorTerminal L hi)= -(((mat A.transpose^m) b) (detectorTerminal L hi)*physicalY A (10+L))) : False := by
  let t := detectorTerminal L hi
  let β := (mat A.transpose^m) b
  let y := physicalY A (10+L)
  have tl : t.val=10+L := rfl
  obtain ⟨v,hv,late,_,detLive,⟨N⟩⟩:=exists_native_newton_frame ha ho lo hi chart supp
  have zeroAux : (L=5 ∨ (0:Fin 16→K) (Fin.last 15)≠0) ∨ 1≤m := by
    by_cases full : L=5
    · exact Or.inl (Or.inl full)
    · exact Or.inr (by omega)
  have bTail (i : Fin 16) (il : 10+L+1 ≤ i.val) : β i=0 := by
    have ie : i=Fin.last 15 := Fin.ext (by change i.val=15;have := i.isLt;omega)
    have mp : 1≤m := by have := i.isLt;omega
    rw [ie]
    exact beta_tap_row_last_zero ha mp
  have bEq : ℓ t= -(β t*y) := endEquation
  have lr : ℓ t≠0 := detLive (Fin.last L)
  have product : β t*y≠0 := neg_ne_zero.mp (bEq ▸ lr)
  have nonY : y≠0 := fun z=>product (by rw [z,mul_zero])
  have nonB : β t≠0 := fun z=>product (by rw [z,zero_mul])
  have easyTail (i : Fin 16) (il : t < i) : β i=0 := by
    apply bTail
    have e : t.val < i.val := il
    omega
  have γlast : N.γ m L≠0 := by
    change tap A b m (N.v L)≠0
    rw [←row_tap_eq,show (mat A.transpose^m) b=β from rfl]
    have l : LateAt t.val (N.v L) := by rw [tl];exact N.chronology _ le_rfl
    rw [row_when_tail_is_zero β _ t l easyTail]
    exact mul_ne_zero nonB (N.leading L le_rfl)
  have pay : chainClockPaid N.a (N.γ m) (fun j=>physicalY A (10+j)) m L := by
    intro j k f
    exact N.clock_paid ha ho hv m zeroAux j k (by omega) (by omega)
  have pen : chainRead N.a (N.γ m) (L-1) 0=0 := by
    rw [←N.read ha m zeroAux (L-1) 0,N.initial,show m+(L-1)=4 by omega]
    exact native_fin16_penultimate_zero ha ho hv late
  have obstruction (β' : Fin 16→K) (shift : ℕ) (sp : shift≤2)
      (domain : HasBetaOrder shift 9 A β')
      (ends : L=4 → β' (Fin.last 15)=0)
      (reads : ∀ j,1≤j → j≤L → row β' (N.v j)=0) : False := by
    have chop := prefix_hasBeta_of_suffix_zero ha domain (by decide : 11≤16)
      (row_zero_late_from_newton N β' ends reads)
    have non := weighted_nine_at_least_twelve (prefix_strict_lower ha (by decide : 11≤16)) chop sp (by decide)
    omega
  rcases one_detector_shift_mask (by omega : 1≤L) γlast pay N.distinct with all | stop
  · have force := one_detector_shift_forced (by omega : 1≤L) γlast pay all pen
    have γzero := N.interior_reads_zero ha ho hv hShift zeroAux all force
    let β' := β+(1/y)•ℓ
    have adj (v : Fin 16→K) : row β' v=row β v+(1/y)*row ℓ v := by
      rw [show β'=β+(1/y)•ℓ from rfl,row_add_left,row_smul_left]
    have erased (i : Fin 16) (il : 10+L+1 ≤ i.val) : β' i=0 := by
      change β i+(1/y)*ℓ i=0
      rw [bTail i il,supp i il,mul_zero,add_zero]
    have endpoint : β' t=0 := by
      change β t+(1/y)*ℓ t=0
      rw [bEq]
      field_simp [nonY] <;> ring
    have kernel (j : ℕ) (jl : j<L) : row ℓ (N.v j)=0 := by
      have d := ((chart.lower j jl _).mp (Submodule.mem_sup_left (N.paid hv (by omega)))).2 0 (by omega)
      rwa [clockMoment_zero] at d
    have bp : HasBetaOrder m 9 A β' := by
      intro t' ht
      have fw : normTree A t'∈treeSpace A (5+(L-1)) :=
        (treeSpace A (5+(L-1))).smul_mem _ (Φ_mem_treeSpace A t' (by omega))
      have d := ((chart.lower (L-1) (by omega) _).mp (Submodule.mem_sup_left fw)).2 0 (by omega)
      rw [clockMoment_zero] at d
      rw [adj,d,mul_zero,add_zero]
      exact betaOrder_of_tap ho (m:=m) (r:=9) (by omega) t' ht
    apply obstruction β' m (by omega) bp (fun a=>erased _ (by change 10+L+1≤15;omega))
    intro j jp jL
    by_cases j' : j<L
    · rw [adj,kernel j j',mul_zero,add_zero,show row β (N.v j)=N.γ m j from row_tap_eq _ _ _ _]
      exact γzero j jp j'
    · have e : j=L := by omega
      subst j
      have l : LateAt t.val (N.v L) := by rw [tl];exact N.chronology _ le_rfl
      have z : ∀ i : Fin 16,t < i → β' i=0 := by
        intro i il
        have E : t.val < i.val := il
        apply erased
        omega
      rw [row_when_tail_is_zero β' _ t l z,endpoint,zero_mul]
  · let next := (mat A.transpose^(m+1)) b
    apply obstruction next (m+1) (by omega) (betaOrder_of_tap ho (by omega))
      (fun _=> beta_tap_row_last_zero ha (by omega))
    intro j jp jL
    change row ((mat A.transpose^(m+1)) b) (N.v j)=0
    rw [row_tap_eq,N.read ha m zeroAux 1 j,chainRead,chainRead]
    by_cases e : j<L
    · rw [stop j jp e,zero_mul]
    · have je : j=L := by omega
      subst j
      by_cases f : L=5
      · rw [N.zeroFiveLast f,zero_mul]
      · have p : 1≤m := by omega
        change N.a L*tap A b m (N.v (L+1))=0
        rw [N.after _ (by omega),endCoord_tap_zero ha p,mul_zero]

end
end RKResearch.Certified.Graded.ERK11BudgetFive
