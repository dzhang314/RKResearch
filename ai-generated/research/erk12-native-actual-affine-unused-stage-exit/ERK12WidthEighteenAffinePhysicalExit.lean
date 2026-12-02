module

public import ERK12WidthEighteenAffineMassIngress
public import ERKAffineTailPhysicalZero
public import ERKDeadColumnAlignment

@[expose] public section

/-! # Physical zero-moment exit at an unused non-anchor retained stage -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

private theorem coord_at (i : Fin 16) : coordinate (K:=K) i i=1 := by
  classical
  simp [coordinate]

private theorem coord_off {i j : Fin 16} (h : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,h]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A physically unused raw-kernel stage outside both affine anchors
cannot have zero folded weighted reflected clock. If it is a literal
copy donor with cancelling weights, the two dead original columns
are cropped directly at genuine order eleven. Otherwise the ordinary
width floor or genuine unit-abscissa alignment applies. -/
theorem actual_width_eighteen_affine_unused_off_anchor_false
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d i : Fin 16} (ia : i≠a) (id : i≠d) (θ : K) (choice : Fin 16⊕K)
    (kernel : AffineUnrepairedKernel A (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice))
    (ingress : AffineMassIngress A b θ choice)
    (dead : ∀ j : Fin 16, prefixMatrix A (pairPrefixBound 16) j i=0)
    (etaZero : linearTailPenultAdvance A (affineReadbackRow a d θ) i=0)
    (silent : linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b i*
      reflectedClock (prefixMatrix A (pairPrefixBound 16)) i=0) : False := by
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let B := prefixMatrix A (pairPrefixBound 16)
  let w := linearTailFold P T b
  let t := pairLast 16
  have u : row (linearTailPenultAdvance A P) (coordinate i)=0 := by rw [row_coordinate]; exact etaZero
  have D : ∀ j, A j (pairIn i)=0 :=
    affine_paid_off_anchor_dead_column strict ia id θ choice dead ((kernel.rawAdvance _).mpr u)
  have Dlast (j : Fin 18) : A j t=0 := strict j t (Fin.le_last j)
  have axis : mat A (coordinate (K:=K) (pairIn i))=0 := by
    funext j
    change row (A j) (coordinate (pairIn i))=0
    rw [row_coordinate]
    exact D j
  have offRead (α : K) : affineReadbackRow a d α i=0 := by
    change (((1-α) • coordinate (K:=K) a+α • coordinate d) : Fin 16→K) i=0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord_off ia,coord_off id,mul_zero,add_zero]
  have weight : w i=b (pairIn i)+b t*T i := by
    change b (pairIn i)+b (pairPenult 16)*P i+b t*T i=b (pairIn i)+b t*T i
    rw [show P i=0 from offRead θ,mul_zero,add_zero]
  have clock : reflectedClock B i=reflectedClock A (pairIn i) := by
    have c := Φ_prefix strict (pairPrefixBound 16) (.leaf ◂ .leaf)
    have kept : nodes B=prefixRestrict (pairPrefixBound 16) (nodes A) := by
      simpa only [Φ,one_mul] using c
    change 1-nodes B i=1-nodes A (pairIn i)
    rw [kept]
    rfl
  have ordinary (wEq : w i=b (pairIn i)) : False := by
    by_cases raw : b (pairIn i)=0
    · exact actual_width_eighteen_dead_raw_column_false strict ho _ raw axis
    · change w i*reflectedClock B i=0 at silent
      rw [wEq,clock] at silent
      have zero : reflectedClock A (pairIn i)=0 := (mul_eq_zero.mp silent).resolve_left raw
      have unit : nodes A (pairIn i)=1 := (sub_eq_zero.mp zero).symm
      exact no (strict_unused_live_unit_aligns (n:=17) strict ho (by decide) _ D raw unit)
  cases eqChoice : choice with
  | inr α =>
    apply ordinary
    have Ti : T i=0 := by
      change affineTailTerminalReadback a d choice i=0
      rw [eqChoice]
      exact offRead α
    rw [weight,Ti,mul_zero,add_zero]
  | inl x =>
    by_cases xi : x=i
    · subst x
      have Ti : T i=1 := by
        change affineTailTerminalReadback a d choice i=1
        rw [eqChoice]
        exact coord_at i
      have c10 : nodes A∈treeSpace A 10 := by
        have e := Φ_mem_treeSpace A (.leaf ◂ .leaf) (j:=10) (by decide)
        simpa only [Φ,one_mul] using e
      have oneClock : nodes A t=nodes A (pairIn i) := ingress.terminalCopy i eqChoice _ c10
      have offA : reflectedClock A (pairIn i)≠0 := by
        have h := (actual_width_eighteen_nonalignable_terminal_contacts strict ho no).1
        change (1:K)-nodes A t≠0 at h
        change (1:K)-nodes A (pairIn i)≠0
        rwa [oneClock] at h
      have z : w i=0 := by
        change w i*reflectedClock B i=0 at silent
        rw [clock] at silent
        exact (mul_eq_zero.mp silent).resolve_right offA
      rw [weight,Ti,mul_one] at z
      have paid : HasOrder 11 A b := fun t ht=>ho t (ht.trans (by decide))
      have distinct : pairIn i≠t := by
        intro e
        have h := congrArg Fin.val e
        change i.val=17 at h
        omega
      obtain ⟨V,m,st,ord⟩ := strict_crop_two_unused_equal_profile_weights (n:=16)
        strict paid distinct D Dlast z (fun u hu=>
          (ingress.terminalCopy i eqChoice _ (Φ_mem_treeSpace A u hu)).symm)
      exact floor V m st ord
    · apply ordinary
      have Ti : T i=0 := by
        change affineTailTerminalReadback a d choice i=0
        rw [eqChoice]
        exact coord_off (fun h=>xi h.symm)
      rw [weight,Ti,mul_zero,add_zero]

#print axioms actual_width_eighteen_affine_unused_off_anchor_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
