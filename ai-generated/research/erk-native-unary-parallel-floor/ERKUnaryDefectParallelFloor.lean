module

public import ERKReplaceSilentTerminalClone
public import ERKSwapParallelTerminalRows
public import ERKThreeAdjointPenultimate

@[expose] public section

/-! # If the next order cannot fit in the width, a unary gap forces two paid parallel rows -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}

section Final
variable {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b η : Fin (n+1) → K} {κ : K}

private theorem literal_last_adjoint_read (strict : ∀ i j, i ≤ j → A i j=0) (k : ℕ) :
    reflectedStageRow A b k (Fin.last n)=
      -(b (Fin.last n)*(reflectedClock A (Fin.last n))^(k+1)) := by
  have tail (i : Fin (n+1)) (hi : Fin.last n < i) : reflectedStageWeight A b k i=0 :=
    False.elim (not_lt_of_ge (Fin.le_last i) hi)
  have e : (Aᵀ*ᵥreflectedStageWeight A b k) (Fin.last n)=0 :=
    transpose_tail_zero strict tail le_rfl
  simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,e,smul_zero,zero_sub,reflectedStageWeight]

theorem strict_unary_gap_final_data
    (floor : ∀ (T : Matrix (Fin (n+1)) (Fin (n+1)) K) (w : Fin (n+1) → K),
      (∀ i j, i ≤ j → T i j=0) → HasOrder p T w → False)
    (strict : ∀ i j, i ≤ j → A i j=0) (enough : 3 ≤ p)
    (ord : HasOrder (p-1) A b) (gap : HasOnlyUnaryDefect p A b η κ)
    (pay : η∈annih (treeSpace A (p-3))) (kn : κ≠0)
    (first : reflectedStageRow A b 0 = (-κ) • η) :
    let t := Fin.last n
    b t≠0 ∧ reflectedClock A t≠0 ∧ η t≠0 ∧
      κ*η t=b t*reflectedClock A t := by
  let t := Fin.last n
  have val : κ*η t=b t*reflectedClock A t := by
    have a := congrFun first t
    change reflectedStageRow A b 0 (Fin.last n) = (-κ)*η t at a
    rw [literal_last_adjoint_read strict,show 0+1=1 by decide,pow_one] at a
    linear_combination a
  have last : b t≠0 := by
    intro z
    have ez : η t=0 := by
      rw [z,zero_mul] at val
      exact (mul_eq_zero.mp val).resolve_left kn
    obtain ⟨T,w,st,op⟩ := strict_silent_terminal_repairs_unary_defect strict enough ord gap z ez pay
    exact floor T w st op
  have off : reflectedClock A t≠0 := by
    intro z
    have ez : η t=0 := by
      rw [z,mul_zero] at val
      exact (mul_eq_zero.mp val).resolve_left kn
    have early (i : Fin (n+1)) (hi : t ≤ i) : η i=0 := by
      rw [le_antisymm (Fin.le_last i) hi]
      exact ez
    obtain ⟨T,st,op,_⟩ := strict_late_row_repairs_unary_defect strict enough ord gap t last early pay
    exact floor T b st op
  have nz : η t≠0 := by
    intro z
    rw [z,mul_zero] at val
    exact (mul_ne_zero last off) val.symm
  exact ⟨last,off,nz,val⟩

end Final

section Penult
variable {A : Matrix (Fin (n+2)) (Fin (n+2)) K} {b η : Fin (n+2) → K} {κ : K}

theorem strict_unary_gap_parallel_last_two
    (floor : ∀ (T : Matrix (Fin (n+2)) (Fin (n+2)) K) (w : Fin (n+2) → K),
      (∀ i j, i ≤ j → T i j=0) → HasOrder p T w → False)
    (strict : ∀ i j, i ≤ j → A i j=0) (enough : 3 ≤ p)
    (ord : HasOrder (p-1) A b) (gap : HasOnlyUnaryDefect p A b η κ)
    (pay : η∈annih (treeSpace A (p-3))) (kn : κ≠0)
    (live : b (pairLast n)≠0) (off : reflectedClock A (pairLast n)≠0)
    (lines : ∀ k : ℕ, k ≤ 2 → reflectedStageRow A b k =
      (-(κ * (reflectedClock A (pairLast n))^k)) • η) :
    let t := pairLast n
    let a := pairPenult n
    A t a=0 ∧ b a≠0 ∧ reflectedClock A a=reflectedClock A t ∧
      κ*η a=b a*reflectedClock A t := by
  let t := pairLast n
  let a := pairPenult n
  let y := reflectedClock A t
  let z := reflectedClock A a
  have tap (w : Fin (n+2) → K) : (Aᵀ*ᵥw) a=A t a*w t := by
    change (∑ i : Fin (n+2),A i a*w i)=A t a*w t
    apply Finset.sum_eq_single t
    · intro i _ diff
      have early : i ≤ a := by
        change i.val ≤ n
        have h := i.isLt
        have e : i.val≠n+1 := fun v=>diff (Fin.ext v)
        omega
      rw [strict i a early,zero_mul]
    · simp
  have eq (k : ℕ) (hk : k ≤ 2) :
    ((k+1:ℕ):K)*b t*y^k*A t a = b a*z^(k+1)-κ*y^k*η a := by
    have q := congrFun (lines k hk) a
    simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tap,reflectedStageWeight] at q
    change ((k+1:ℕ):K)*(A t a*(b t*y^k))-b a*z^(k+1)=(-(κ*y^k))*η a at q
    linear_combination q
  have h0 : b t*A t a=b a*z-κ*η a := by simpa using eq 0 (by decide)
  have h1 : 2*b t*y*A t a=b a*z^2-κ*y*η a := by simpa using eq 1 (by decide)
  have h2 : 3*b t*y^2*A t a=b a*z^3-κ*y^2*η a := by simpa using eq 2 (by decide)
  obtain ⟨no,alt,rawEta⟩ := three_collinear_adjoints_penultimate live off kn h0 h1 h2
  have must : b a*z≠0 := by
    intro zero
    let e : Equiv.Perm (Fin (n+2)) := Equiv.swap a t
    have re := erk_permute_unary_grade e ord gap pay
    have st : ∀ i j, i ≤ j → (A.submatrix e e) i j=0 :=
      strict_swap_last_two strict no
    have et : e t=a := Equiv.swap_apply_right a t
    have he : (η ∘ e) (Fin.last (n+1))=0 := by
      change η (e t)=0
      rw [et]
      exact rawEta zero
    by_cases silent : b a=0
    · have be : (b ∘ e) (Fin.last (n+1))=0 := by
        change b (e t)=0
        rw [et,silent]
      obtain ⟨T,w,st',p'⟩ := strict_silent_terminal_repairs_unary_defect
        st enough re.1 re.2.1 be he re.2.2
      exact floor T w st' p'
    · have be : (b ∘ e) t≠0 := by
        change b (e t)≠0
        rw [et]
        exact silent
      have early (i : Fin (n+2)) (hi : t ≤ i) : (η ∘ e) i=0 := by
        rw [le_antisymm (Fin.le_last i) hi]
        exact he
      obtain ⟨T,st',p',_⟩ := strict_late_row_repairs_unary_defect
        st enough re.1 re.2.1 t be early re.2.2
      exact floor T (b ∘ e) st' p'
  have c : z=y := alt.resolve_left must
  have pen : b a≠0 := by
    intro e
    exact must (by rw [e,zero_mul])
  have last : κ*η a=b a*y := by
    rw [no,mul_zero,c] at h0
    linear_combination h0
  exact ⟨no,pen,c,last⟩

end Penult

#print axioms strict_unary_gap_final_data
#print axioms strict_unary_gap_parallel_last_two

end
end RKResearch.Certified.Graded.Reverse
