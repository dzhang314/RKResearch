module

public import ERK12WidthEighteenAffinePhysicalExit
public import ERKAffineRawAdjointTerminal
public import ERKAffineTailCoordinatePairing
public import ERK12WidthEighteenAffineUnrepairedPairing

@[expose] public section

/-! # Either zero moment forces the still-unrepaired last pair to be live and parallel -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

private theorem point_off {j k : Fin 16} (off : k≠j) : coordinate (K:=K) j k=0 := by
  classical
  simp [coordinate,off]

/-- This is a raw prefix conclusion and not the analogous repaired
nonexceptional claim. Both last physical row weights are nonzero. -/
structure AffineExceptionalParallel (A : Matrix (Fin 18) (Fin 18) K)
    (w η : Fin 16→K) : Prop where
  lastLive : w (Fin.last 15)≠0
  penultLive : w (pairPenult 14)≠0
  same : nodes A (pairIn (pairPenult 14))=nodes A (pairIn (Fin.last 15))
  off : reflectedClock A (pairIn (Fin.last 15))≠0
  noTap : A (pairIn (Fin.last 15)) (pairIn (pairPenult 14))=0
  balance : row η (w (Fin.last 15) • coordinate (K:=K) (pairPenult 14)-
    w (pairPenult 14) • coordinate (Fin.last 15))=0

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- With either centered affine moment zero, the original pure
pairings prevent a silent anchor and the literal dead-column exit
prevents a silent non-anchor. The last two unrepaired retained rows
are consequently both live and at the same off-unit abscissa. -/
theorem actual_width_eighteen_affine_exceptional_parallel
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a≠d) (θ : K) (choice : Fin 16⊕K)
    (same : nodes A (pairIn a)=nodes A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    (kernel : AffineUnrepairedKernel A (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice))
    (ingress : AffineMassIngress A b θ choice) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let w := linearTailFold P T b
    (w d=0 ∨ w d+affineTailQuadraticCoefficient θ choice b=0) →
      AffineExceptionalParallel A w (linearTailPenultAdvance A P) := by
  let hk := pairPrefixBound 16
  let F : (Fin 18→K) →ₗ[K] (Fin 16→K) := prefixRestrict hk
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let B := prefixMatrix A hk
  let w := linearTailFold P T b
  let η := linearTailPenultAdvance A P
  let κ := linearTailDiscrepancyCoefficient A b
  let δ := affineTailQuadraticCoefficient θ choice b
  let i := pairPenult 14
  let j := Fin.last 15
  let c : Fin 16→K := fun j=>nodes A (pairIn j)
  let y := reflectedClock B j
  let z := reflectedClock B i
  change (w d=0 ∨ w d+δ=0) → AffineExceptionalParallel A w η
  intro mass
  have nonaligned : firstSeed A b≠0 := fun e=>no ⟨A,b,strict,ho,e⟩
  have st : ∀ i j,i≤j → B i j=0 := prefix_strict_lower strict hk
  have clk (j : Fin 16) : nodes B j=c j := by
    have q := Φ_prefix strict hk (.leaf ◂ .leaf)
    have k : nodes B=F (nodes A) := by simpa only [Φ,one_mul] using q
    exact congrFun k j
  have yOriginal (q : Fin 16) : reflectedClock B q=reflectedClock A (pairIn q) := by
    change 1-nodes B q=1-c q
    rw [clk]
  have c9 : nodes A∈treeSpace A 9 := by
    have e := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=9) (by decide)
    simpa only [Φ,one_mul] using e
  have cp : nodes A (pairPenult 16)=c a := by
    have e := congrFun (graph _ c9) (pairPenult 16)
    rw [linearTailCopy_penult,affineReadbackRow_at] at e
    change c a+θ*(c d-c a)=nodes A (pairPenult 16) at e
    have same' : c d=c a := same.symm
    rw [same',sub_self,mul_zero,add_zero] at e
    exact e.symm
  have ya : reflectedClock B a≠0 := by
    intro h
    apply ingress.affineClockOff
    change 1-nodes A (pairPenult 16)=0
    rw [cp,←clk a]
    exact h
  have yd : reflectedClock B d≠0 := by
    intro h
    apply ya
    change 1-nodes B a=0
    change 1-nodes B d=0 at h
    have eq : c a=c d := same
    rw [clk a,eq,←clk d]
    exact h
  obtain ⟨f,hf,separate⟩ := actual_width_eighteen_same_clock_pure_quintic_separates floor strict ho f6 no ad same
  have df : F f d-F f a≠0 := sub_ne_zero.mpr separate.symm
  have eigenCoord (q : Fin 16) : diag c (coordinate (K:=K) q)=c q • coordinate q := by
    funext k
    by_cases e : k=q
    · subst k
      simp only [diag_apply,Pi.smul_apply,smul_eq_mul]
    · simp only [diag_apply,Pi.smul_apply,smul_eq_mul,point_off e,mul_zero]
  have paidCoord (q : Fin 16) (h : η q=0) : row b (S (coordinate q)*S (F f))=0 := by
    have h0 : row η (coordinate q)=0 := by rw [row_coordinate,h]
    exact actual_width_eighteen_affine_kernel_pure_product_zero strict ho f6 nonaligned a d θ choice
      same graph kernel (coordinate q) h0 (c q) (eigenCoord q) f hf
  have badA (silent : w a*reflectedClock B a=0) (h : η a=0) : False := by
    have wa : w a=0 := (mul_eq_zero.mp silent).resolve_right ya
    have p := affine_tail_first_anchor_bilinear_read ad θ choice b (F f)
    change row b (S (coordinate a)*S (F f))=w a*F f a-δ*(F f d-F f a) at p
    rw [paidCoord a h,wa,zero_mul,zero_sub] at p
    exact neg_ne_zero.mpr (mul_ne_zero ingress.quadraticNonzero df) p.symm
  have badD (silent : w d*reflectedClock B d=0) (h : η d=0) : False := by
    have wd : w d=0 := (mul_eq_zero.mp silent).resolve_right yd
    rcases mass with _|m2
    · have p := affine_tail_second_anchor_bilinear_read ad θ choice b (F f)
      change row b (S (coordinate d)*S (F f))=w d*F f a+(w d+δ)*(F f d-F f a) at p
      rw [paidCoord d h,wd,zero_mul,zero_add,zero_add] at p
      exact (mul_ne_zero ingress.quadraticNonzero df) p.symm
    · rw [wd,zero_add] at m2
      exact ingress.quadraticNonzero m2
  have exclude (q : Fin 16) (dead : ∀ k,B k q=0) (z : w q*reflectedClock B q=0) (h : η q=0) : False := by
    by_cases ha : q=a
    · subst q
      exact badA z h
    · by_cases hd : q=d
      · subst q
        exact badD z h
      · exact actual_width_eighteen_affine_unused_off_anchor_false floor strict ho no ha hd θ choice
          kernel ingress dead h z
  have raw := actual_width_eighteen_affine_raw_adjoint_rows floor strict ho f6 no ad θ choice same graph kernel
  have kn : κ≠0 := (actual_width_eighteen_linear_tail_paid floor strict ho f6 no P T graph).nonzero
  have tests := strict_three_raw_terminal_tests (n:=14) st kn raw.1 raw.2
  have hLast : κ*η j=w j*y := tests.1
  have lastSafe : w j*y≠0 := by
    intro zero
    have h : η j=0 := (mul_eq_zero.mp (hLast.trans zero)).resolve_left kn
    exact exclude j (fun k=>st k j (Fin.le_last k)) zero h
  have lastLive : w j≠0 := fun h=>lastSafe (by rw [h,zero_mul])
  have lastOff : y≠0 := fun h=>lastSafe (by rw [h,mul_zero])
  obtain ⟨tap,alt,silentEta,hPen⟩ := tests.2 lastLive lastOff
  have deadPen (k : Fin 16) : B k i=0 := by
    by_cases top : k=j
    · subst k
      exact tap
    · apply st
      change k.val≤14
      have noLast : k.val≠15 := fun e=>top (Fin.ext e)
      have limit := k.isLt
      omega
  have penSafe : w i*z≠0 := fun zero=>exclude i deadPen zero (silentEta zero)
  have penLive : w i≠0 := fun h=>penSafe (by rw [h,zero_mul])
  have sameY : z=y := alt.resolve_left penSafe
  have sameC : c i=c j := by
    change (1:K)-nodes B i=1-nodes B j at sameY
    rw [clk i,clk j] at sameY
    linear_combination -sameY
  have offJ : reflectedClock A (pairIn j)≠0 := fun h=>lastOff ((yOriginal j).trans h)
  have bal : row η (w j • coordinate i-w i • coordinate j)=0 := by
    have hh : κ*η i=w i*z := hPen
    rw [sameY] at hh
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ kn
    rw [mul_zero]
    linear_combination w j*hh-w i*hLast
  exact ⟨lastLive,penLive,sameC,offJ,tap,bal⟩

#print axioms actual_width_eighteen_affine_exceptional_parallel

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
