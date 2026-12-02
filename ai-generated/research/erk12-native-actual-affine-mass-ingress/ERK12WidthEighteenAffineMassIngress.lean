module

public import ERK12WidthEighteenAffineUnrepairedKernel
public import ERK12WidthEighteenFeatureMultipliers
public import RKCert.ReviewedNative.MergeEqualRows
public import RKCert.ReviewedNative.ERKOrderTwelveEndpoint

@[expose] public section

/-! # Actual nonzero quadratic correction, exact terminal copy, and affine clock -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

/-- These are original-coordinate facts, prior to any moment fit. -/
structure AffineMassIngress (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (θ : K) (choice : Fin 16⊕K) : Prop where
  quadraticNonzero : affineTailQuadraticCoefficient θ choice b≠0
  affineClockOff : reflectedClock A (pairPenult 16)≠0
  terminalCopy : ∀ x : Fin 16, choice=Sum.inl x →
    ∀ v∈treeSpace A 10, v (pairLast 16)=v (pairIn x)

private theorem fold_zero_from_early_tail (P T : Fin 16→K) (r : Fin 18→K)
    (fold : linearTailFold P T r=0) (hp : r (pairPenult 16)=0) (ht : r (pairLast 16)=0) : r=0 := by
  have Fzero : prefixRestrict (pairPrefixBound 16) r=0 := by
    simpa only [linearTailFold,hp,ht,zero_smul,add_zero] using fold
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · exact ht
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · exact hp
    · exact congrFun Fzero k

private theorem coord_at (i : Fin 16) : coordinate (K:=K) i i=1 := by
  classical
  simp [coordinate]

private theorem coord_off {i j : Fin 16} (h : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,h]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- In the true minimum-width eigenrow case, the signed correction is
exactly κ θ(θ−1). If the terminal readback is literal, the earlier
representative is a true original grade-ten copy, not only an affine
read. In either chart the actual affine abscissa is off unit. -/
theorem actual_width_eighteen_affine_mass_ingress
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a≠d) (θ : K) (θ0 : θ≠0) (θ1 : θ≠1) (choice : Fin 16⊕K)
    (sameClock : nodes A (pairIn a)=nodes A (pairIn d))
    {eig : K} (eigen : diag (nodes A) (firstSeed A b)=eig • firstSeed A b)
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v) : AffineMassIngress A b θ choice := by
  let hk := pairPrefixBound 16
  let F : (Fin 18→K) →ₗ[K] (Fin 16→K) := prefixRestrict hk
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let p := pairPenult 16
  let t := pairLast 16
  let r := firstSeed A b
  let κ := linearTailDiscrepancyCoefficient A b
  let Γ := affineTailTerminalQuadratic choice
  let c := nodes A
  have nonalign : r≠0 := fun h=>no ⟨A,b,strict,ho,h⟩
  have contacts := actual_width_eighteen_nonalignable_terminal_contacts strict ho no
  have rt : r t≠0 := contacts.2.1
  have paid := actual_width_eighteen_linear_tail_paid floor strict ho f6 no P T graph
  have kernel := actual_width_eighteen_affine_unrepaired_kernel floor strict ho f6 no a d θ choice sameClock graph
  have graph9 (u : Fin 16→K) : S u∈treeSpace A 9 := kernel.graphNine u
  have ann : r∈annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have residMoment : r p*θ*(θ-1)+r t*Γ=0 := by
    let v := coordinate (K:=K) d
    have prod := actual_nonaligned_ninth_eigen_products strict ho f6 nonalign eigen
      (S v) (graph9 v) (S v) (graph9 v)
    have z : row r (S v*S v)=0 := mem_annih.mp ann _ prod
    have zz : row (linearTailFold P T r) (v*v)=0 := by rw [paid.firstFold]; simp only [row_apply,zero_dotProduct]
    have q := affine_tail_weighted_product_defect a d θ choice r v v
    change row r (S v*S v)-row (linearTailFold P T r) (v*v)=
      affineTailQuadraticCoefficient θ choice r*(v d-v a)*(v d-v a) at q
    have vv : v d-v a=1 := by rw [show v d=1 from coord_at d,show v a=0 from coord_off ad,sub_zero]
    rw [z,zz,sub_self,vv,mul_one,mul_one] at q
    exact q.symm
  have ratio : Γ=-(r p/r t)*θ*(θ-1) := by
    apply mul_left_cancel₀ rt
    have e : r p/r t*r t=r p := div_mul_cancel₀ _ rt
    linear_combination residMoment + θ*(θ-1)*e
  have delta : affineTailQuadraticCoefficient θ choice b=κ*θ*(θ-1) := by
    change b p*θ*(θ-1)+b t*Γ=(b p-b t*(r p/r t))*θ*(θ-1)
    rw [ratio]
    ring
  have pZero (x : Fin 16) (hx : choice=Sum.inl x) : r p=0 := by
    have g : Γ=0 := congrArg affineTailTerminalQuadratic hx
    have z := residMoment
    rw [g,mul_zero,add_zero] at z
    have zz : r p*θ=0 := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr θ1)
    exact (mul_eq_zero.mp zz).resolve_right θ0
  have literalRead (x : Fin 16) (hx : choice=Sum.inl x) (v : Fin 18→K) :
      row r v=r t*(v t-v (pairIn x)) := by
    have f := linearTailFold_error P T r v
    change row r v-row (linearTailFold P T r) (F v)=
      r p*(v p-row P (F v))+r t*(v t-row T (F v)) at f
    have f0 : row (linearTailFold P T r) (F v)=0 := by rw [paid.firstFold]; simp only [row_apply,zero_dotProduct]
    have read : row T (F v)=v (pairIn x) := by
      change row (affineTailTerminalReadback a d choice) (F v)=_
      rw [hx]
      change row (coordinate x) (F v)=_
      calc
        row (coordinate x) (F v) = F v x := by rw [row_apply,dotProduct_comm,←row_apply,row_coordinate]
        _ = v (pairIn x) := rfl
    rw [f0,sub_zero,pZero x hx,zero_mul,zero_add,read] at f
    exact f
  have ccopy : S (F c)=c := by
    have q := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=9) (by decide)
    exact graph _ (by simpa only [Φ,one_mul] using q)
  have pc : c p=c (pairIn a) := by
    have e := congrFun ccopy p
    change linearTailCopy P T (F c) p=c p at e
    simp only [p,linearTailCopy_penult,P,affineReadbackRow_at,F,prefixRestrict_apply] at e
    change c (pairIn a)+θ*(c (pairIn d)-c (pairIn a))=c p at e
    have ca : c (pairIn d)=c (pairIn a) := sameClock.symm
    rw [ca,sub_self,mul_zero,add_zero] at e
    exact e.symm
  have off : reflectedClock A p≠0 := by
    intro unit
    have u0 : (1:K)-c p=0 := unit
    have bc : c p=1 := (sub_eq_zero.mp u0).symm
    cases eqChoice : choice with
    | inr α =>
      have tc : c t=c (pairIn a) := by
        have e := congrFun ccopy t
        change linearTailCopy P (affineTailTerminalReadback a d choice) (F c) t=c t at e
        rw [eqChoice] at e
        simp only [t,linearTailCopy_last,affineTailTerminalReadback,affineReadbackRow_at,F,
          prefixRestrict_apply] at e
        change c (pairIn a)+α*(c (pairIn d)-c (pairIn a))=c t at e
        have ca : c (pairIn d)=c (pairIn a) := sameClock.symm
        rw [ca,sub_self,mul_zero,add_zero] at e
        exact e.symm
      have endUnit : reflectedClock A t=0 := by
        change 1-c t=0
        rw [tc,←pc,bc,sub_self]
      exact contacts.1 endUnit
    | inl x =>
      have bT : b t≠0 := actual_width_eighteen_last_physical_weight_ne_zero strict ho
      have point : r p=(mat A.transpose b) p-b p*reflectedClock A p := by
        have w0 : reflectedStageWeight A b 0=b := by funext i; simp [reflectedStageWeight]
        change reflectedStageRow A b 0 p=_
        simp only [reflectedStageRow,w0,Nat.zero_add,Nat.cast_one,one_smul,Pi.sub_apply,
          reflectedStageWeight,pow_one,mat_apply]
      have take : A t p=0 := by
        have r0 : r p=0 := pZero x eqChoice
        rw [point,show (mat A.transpose b) p=A t p*b t from mat_transpose_penultimate strict _,
          unit,mul_zero,sub_zero] at r0
        exact (mul_eq_zero.mp r0).resolve_right bT
      let z := mat A.transpose r
      have zp : z p=0 := by
        change (mat A.transpose r) p=0
        rw [show (mat A.transpose r) p=A t p*r t from mat_transpose_penultimate strict _,take,zero_mul]
      have zt : z t=0 := mat_transpose_last strict _
      have z0 : z=0 := fold_zero_from_early_tail P T z paid.advanceFold zp zt
      have equal (j : Fin 18) : A (pairIn x) j=A t j := by
        have e := literalRead x eqChoice (mat A (coordinate j))
        have u0 : row r (mat A (coordinate j))=0 := by
          rw [←row_mat_transpose,show mat A.transpose r=0 from z0]
          simp only [row_apply,zero_dotProduct]
        rw [u0,show mat A (coordinate (K:=K) j) t=A t j from row_coordinate (A t) j,
          show mat A (coordinate (K:=K) j) (pairIn x)=A (pairIn x) j from row_coordinate (A (pairIn x)) j] at e
        exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left rt)).symm
      have prior : pairIn x<t := by
        change x.val<17
        omega
      obtain ⟨B,w,st,ord⟩ := exists_merge_equal_rows (n:=17) strict ho prior equal
      exact (by decide : ¬18≤17) (ord.erk_order_twelve_stages_field st)
  refine ⟨?_,off,?_⟩
  · rw [delta]
    exact mul_ne_zero (mul_ne_zero paid.nonzero θ0) (sub_ne_zero.mpr θ1)
  · intro x hx v hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((literalRead x hx v).symm.trans
      (mem_annih.mp ann _ hv))).resolve_left rt)

#print axioms actual_width_eighteen_affine_mass_ingress

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
