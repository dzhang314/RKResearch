module

public import RKCert.ReviewedNative.GradedPathHeightFourSingletons
public import RKCert.ReviewedNative.GradedPathHeightSingletonCensus

@[expose] public section

/-! Passage from literal scalar words to eight strict edges.  A
nonzero true six-hop sum is sufficient even when all seven-hop
contributions cancel. No common-clock or order assumption is present. -/
namespace RKResearch.Certified.GradedPathHeight.Words
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [Field R]
variable {N : Matrix I I R} {b : I→R}

theorem steps_of_bw_ne : ∀ (n : ℕ) (j : I),bw N n b j≠0 → Steps N b n j := by
  intro n
  induction n with
  | zero =>
    intro j nz
    change b j≠0
    simpa only [bw,pow_zero,Matrix.vecMul_one] using nz
  | succ n ih =>
    intro j nz
    rw [bw,pow_succ,← Matrix.vecMul_vecMul] at nz
    change (∑ i,(b ᵥ* N^n) i*N i j)≠0 at nz
    obtain ⟨i,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    exact ⟨i,fun z=>e (by rw [z,mul_zero]),ih i (fun z=>e (by change (b ᵥ* N^n) i=0 at z; rw [z,zero_mul]))⟩

theorem has_steps_of_paid {n : ℕ} (nz : b ⬝ᵥ fw N n 1≠0) : ∃ j,Steps N b n j := by
  change b ⬝ᵥ (N^n *ᵥ 1)≠0 at nz
  rw [Matrix.dotProduct_mulVec] at nz
  change (∑ i,(b ᵥ* N^n) i*(1:I→R) i)≠0 at nz
  obtain ⟨i,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  exact ⟨i,steps_of_bw_ne n i (fun z=>e (by change (b ᵥ* N^n) i=0 at z; rw [z,zero_mul]))⟩

omit [DecidableEq I] in
private theorem over_top (D : Profile N b 6) {x : I→R} (hx : D.Col 7 x) : b ⬝ᵥ x=0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_contra nz
  have hb : b i≠0 := fun z=>nz (by rw [z,zero_mul])
  have vx : x i≠0 := fun z=>nz (by rw [z,mul_zero])
  have active := D.output i hb
  have up := D.bound i active
  have lo := hx i active vx
  omega

private theorem six_start (D : Profile N b 6) (r : ℕ) : D.Col r (fw N r 1) := by
  simpa only [Nat.zero_add,fw] using D.col_power (D.all_col (1:I→R)) r

omit [Fintype I] [DecidableEq I] in
private theorem six_mark (D : Profile N b 6) (c : I→R) {i : I} {r : ℕ} {x : I→R}
    (u : D.Alone r i) (hx : D.Col r x) : D.Col (r+1) (diag c (c i) x) :=
  D.mark_col hx (fun j hj h=>by rw [u.2.2 j hj h,sub_self])

theorem six_single (D : Profile N b 6) (c : I→R) {r : ℕ} {i : I}
    (up : r≤6) (u : D.Alone r i) : oneRead N c b r (c i)=0 := by
  apply over_top D
  have h := D.col_power (six_mark D c u (six_start D r)) (6-r)
  rwa [show r+1+(6-r)=7 by omega] at h

theorem six_double (D : Profile N b 6) (c : I→R) {r t : ℕ} {i j : I}
    (lt : r<t) (up : t≤6) (u : D.Alone r i) (v : D.Alone t j) :
    twoRead N c b r t (c i) (c j)=0 := by
  apply over_top D
  have left := D.col_power (six_mark D c u (six_start D r)) (t-r-1)
  rw [show r+1+(t-r-1)=t by omega] at left
  have right := D.col_power (six_mark D c v left) (6-t)
  rwa [show t+1+(6-t)=7 by omega] at right

/-- From the paid words alone: at width ten or less, a cancellation of
the seven-hop sum cannot be accommodated by a cover of height at most seven. -/
theorem eight_steps_of_marked (clock : I→R) (alpha : ℕ→R) (width : Fintype.card I≤10)
    (six : b ⬝ᵥ fw N 6 1≠0) (seven : b ⬝ᵥ fw N 7 1=0)
    (cal : ∀ r≤6,∀ z,oneRead N clock b r z=0 → z=alpha r)
    (twice : ∀ r t,0<r → r<t → t<6 → twoRead N clock b r t (alpha r) (alpha t)≠0) :
    ∃ j,Steps N b 8 j := by
  classical
  have someSeven : ∃ j,Steps N b 7 j := by
    by_contra! no
    let D := of_no_longer (H:=6) no
    obtain ⟨i,w⟩ := has_steps_of_paid six
    obtain ⟨r,t,ir,it,pos,lt,up,Rr,T⟩ := D.two_of_seven_levels width (D.all_occupied w)
    have a := cal r (by omega) _ (six_single D clock (by omega) Rr)
    have d := cal t (by omega) _ (six_single D clock (by omega) T)
    have z := six_double D clock lt (by omega) Rr T
    rw [a,d] at z
    exact twice _ _ pos lt up z
  by_contra! no
  let D := of_no_longer (H:=7) no
  obtain ⟨i,w⟩ := someSeven
  obtain ⟨a,k,l,d,ia,ik,il,id,pos,ak,kl,ld,up,A,K,L,T⟩ :=
    D.four_of_eight_levels width (D.all_occupied w)
  exact no_four_singletons D clock alpha seven cal twice pos ak kl ld (by omega) A K L T

end RKResearch.Certified.GradedPathHeight.Words
