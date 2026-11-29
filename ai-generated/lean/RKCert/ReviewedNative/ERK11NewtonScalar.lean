module
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact shift algebra on the literal Newton-tail chain -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
noncomputable section
variable {K : Type*} [Field K]

/-- The kth read at Newton column j, written recursively to preserve
all zero shifts and avoid hidden product divisions. -/
def chainRead (α γ : ℕ→K) : ℕ→ℕ→K
  | 0,j => γ j
  | k+1,j => α j*chainRead α γ k (j+1)

lemma chainRead_nonzero {α γ : ℕ→K} {k j : ℕ}
    (h : chainRead α γ k j≠0) : (∀ i,j≤i → i<j+k → α i≠0) ∧ γ (j+k)≠0 := by
  induction k generalizing j with
  | zero => exact ⟨fun _ lo hi=>False.elim (by omega),h⟩
  | succ k ih =>
    change α j*chainRead α γ k (j+1)≠0 at h
    have nz : α j≠0 := fun h0=>h (by rw [h0,zero_mul])
    have next : chainRead α γ k (j+1)≠0 := fun h0=>h (by rw [h0,mul_zero])
    have t := ih next
    refine ⟨?_,?_⟩
    · intro i le lt
      by_cases e : i=j
      · rwa [e]
      · exact t.1 i (by omega) (by omega)
    · rw [show j+(k+1)=j+1+k by omega]
      exact t.2

lemma chainRead_live {α γ : ℕ→K} {k j : ℕ}
    (hα : ∀ i,j≤i → i<j+k → α i≠0) (hγ : γ (j+k)≠0) : chainRead α γ k j≠0 := by
  induction k generalizing j with
  | zero => exact hγ
  | succ k ih =>
    apply mul_ne_zero (hα j le_rfl (by omega)) (ih (fun i lo hi=>hα i (by omega) (by omega)) ?_)
    rwa [show j+1+k=j+(k+1) by omega]

lemma chainRead_zero_at {α γ : ℕ→K} {k j i : ℕ}
    (lo : j≤i) (hi : i<j+k) (z : α i=0) : chainRead α γ k j=0 := by
  by_contra nz
  exact (chainRead_nonzero nz).1 i lo hi z

lemma chainRead_zero_end {α γ : ℕ→K} {k j : ℕ} (z : γ (j+k)=0) : chainRead α γ k j=0 := by
  by_contra nz
  exact (chainRead_nonzero nz).2 z

/-- One paid clock word with no inner shift. Those words alone suffice
for all three scalar Newton-chain exclusions. -/
abbrev chainClockPaid (α γ y : ℕ→K) (m L : ℕ) : Prop :=
  ∀ j k,j+k+1≤L → y j*chainRead α γ k j+chainRead α γ k (j+1)=
    ((m+k+1:ℕ):K)*chainRead α γ (k+1) j

set_option maxHeartbeats 1500000 in
/-- Either all detector advances are live, or the actual next tap
can feed no detector slot after the first. -/
theorem one_detector_shift_mask {α γ y : ℕ→K} {m L : ℕ} (Lpos : 1≤L)
    (last : γ L≠0) (pay : chainClockPaid α γ y m L)
    (distinct : ∀ i j,i≤L → j≤L → y i=y j → i=j) :
    (∀ j,j<L → α j≠0) ∨ (∀ j,1≤j → j<L → α j=0) := by
  classical
  by_cases ex : ∃ j,j<L ∧ α j≠0
  · obtain ⟨j,jL,jLive⟩ := ex
    let t := Nat.findGreatest (fun j=>α j≠0) (L-1)
    have tL : t<L := by
      have e := Nat.findGreatest_le (P:=fun j=>α j≠0) (L-1)
      change t≤L-1 at e
      omega
    have tLive : α t≠0 := Nat.findGreatest_spec (P:=fun j=>α j≠0) (by omega : j≤L-1) jLive
    have after (j : ℕ) (gt : t<j) (jl : j<L) : α j=0 := by
      by_contra nz
      exact Nat.findGreatest_is_greatest (P:=fun j=>α j≠0) gt (by omega : j≤L-1) nz
    let n := t+1
    have nL : n≤L := by dsimp [n];omega
    have trailing : ∀ d≤L-n,γ (L-d)≠0 := by
      intro d
      induction d with
      | zero => simpa only [Nat.sub_zero] using (fun _ : 0≤L-n=>last)
      | succ d ih =>
        intro fee
        let i := L-(d+1)
        have iEq : i+1=L-d := by dsimp [i];omega
        have zi : α i=0 := after i (by omega) (by dsimp [i];omega)
        have e := pay i 0 (by omega)
        simp only [chainRead,zi,zero_mul,mul_zero] at e
        intro gz
        change γ i=0 at gz
        rw [gz,mul_zero,zero_add,iEq] at e
        exact ih (by omega) e
    have gn : γ n≠0 := by
      have a := trailing (L-n) le_rfl
      rwa [show L-(L-n)=n by omega] at a
    have prv (i : ℕ) (it : i≤t) : α i≠0 := by
      intro iz
      let z := Nat.findGreatest (fun j=>α j=0) t
      have z0 : α z=0 := Nat.findGreatest_spec (P:=fun j=>α j=0) it iz
      have zt : z≤t := Nat.findGreatest_le _
      have lt : z<t := by
        by_contra no
        have e : z=t := by omega
        exact tLive (e ▸ z0)
      have w : chainRead α γ (t-z) (z+1)≠0 := by
        refine chainRead_live (fun i lo hi=>?_) ?_
        · intro bad
          exact Nat.findGreatest_is_greatest (P:=fun j=>α j=0) (by omega : z<i) (by omega : i≤t) bad
        · rwa [show z+1+(t-z)=n by omega]
      have e := pay z (t-z) (by omega)
      rw [chainRead_zero_at (i:=z) le_rfl (by omega) z0,
        chainRead_zero_at (i:=z) le_rfl (by omega) z0,mul_zero,zero_add,mul_zero] at e
      exact w e
    by_cases full : n=L
    · left
      exact fun j jm=>prv j (by omega)
    · right
      have nlt : n<L := by omega
      have y0 (j : ℕ) (before : j<n) : y j=0 := by
        have read : chainRead α γ (n-j) j≠0 := by
          refine chainRead_live (fun i lo hi=>prv i (by omega)) ?_
          rwa [show j+(n-j)=n by omega]
        have stop : α n=0 := after n (by omega) nlt
        have e := pay j (n-j) (by omega)
        rw [chainRead_zero_at (i:=n) (j:=j+1) (k:=n-j) (by omega) (by omega) stop,
          chainRead_zero_at (i:=n) (j:=j) (k:=n-j+1) (by omega) (by omega) stop,add_zero,mul_zero] at e
        exact (mul_eq_zero.mp e).resolve_right read
      have small : n≤1 := by
        by_contra bad
        have cyc := distinct 0 1 (by omega) (by omega) ((y0 0 (by omega)).trans (y0 1 (by omega)).symm)
        omega
      exact fun j hj jl=>after j (by omega) jl
  · right
    intro j _ jl
    by_contra nz
    exact ex ⟨j,jl,nz⟩

/-- The last-but-one coefficient read makes the live chain geometric in
its inverse shifts, without any premise on distinct scalar clock signs. -/
theorem one_detector_shift_forced {α γ y : ℕ→K} {m L : ℕ} (Lpos : 1≤L)
    (last : γ L≠0) (pay : chainClockPaid α γ y m L)
    (all : ∀ j,j<L → α j≠0) (pen : chainRead α γ (L-1) 0=0) :
    ∀ j,j<L → ((m+(L-j):ℕ):K)*α j=1 := by
  have γp : γ (L-1)=0 := by
    by_contra live
    exact (chainRead_live (j:=0) (fun i lo hi=>all i (by omega))
      (by simpa only [Nat.zero_add] using live)) pen
  intro j jl
  let k := L-j-1
  have jj : j+k=L-1 := by dsimp [k];omega
  have jk : j+1+k=L := by dsimp [k];omega
  have z : chainRead α γ k j=0 := chainRead_zero_end (jj.symm ▸ γp)
  have next : chainRead α γ k (j+1)≠0 :=
    chainRead_live (fun i lo hi=>all i (by omega)) (jk.symm ▸ last)
  have e := pay j k (by omega)
  rw [z,mul_zero,zero_add] at e
  have eq : chainRead α γ k (j+1)=((m+k+1:ℕ):K)*α j*chainRead α γ k (j+1) := by
    simpa only [chainRead,mul_assoc] using e
  have f : (1:K)=((m+k+1:ℕ):K)*α j := mul_right_cancel₀ next (by rwa [one_mul])
  rw [show m+(L-j)=m+k+1 by omega]
  exact f.symm

set_option maxHeartbeats 1800000 in
/-- The exact scalar endgame of the invariant hyperplane. Its terminal
advance uses the real final coordinate, not a virtual extra tap. -/
theorem invariant_detector_chain_false {α γ y : ℕ→K} {L : ℕ} (pos : 1≤L)
    (endLive : γ (L+1)≠0)
    (distinct : ∀ i j,i≤L → j≤L → y i=y j → i=j)
    (pay : ∀ j k,j<L → j+k+1≤L+1 → y j*chainRead α γ k j+chainRead α γ k (j+1)=
      ((k+1:ℕ):K)*chainRead α γ (k+1) j)
    (endWord : y L*γ L=α L*γ (L+1))
    (pen : chainRead α γ L 0=0)
    (live : ∃ q,1≤q ∧ q≤L+1 ∧ chainRead α γ q 0≠0) : False := by
  classical
  have stop : α L=0 := by
    by_contra omegaLive
    have e : γ L≠0 := by
      intro z
      rw [z,mul_zero] at endWord
      exact mul_ne_zero omegaLive endLive endWord.symm
    have all (j : ℕ) (jl : j<L) : α j≠0 := by
      intro zero
      let z := Nat.findGreatest (fun i=>α i=0) (L-1)
      have z0 : α z=0 := Nat.findGreatest_spec (P:=fun j=>α j=0) (by omega : j≤L-1) zero
      have zL : z<L := by
        have e := Nat.findGreatest_le (P:=fun i=>α i=0) (L-1)
        change z≤L-1 at e
        omega
      have right : chainRead α γ (L-z) (z+1)≠0 := by
        apply chainRead_live (fun i lo hi=>?_) (by rwa [show z+1+(L-z)=L+1 by omega])
        by_cases atEnd : i=L
        · rwa [atEnd]
        · intro bad
          exact Nat.findGreatest_is_greatest (P:=fun j=>α j=0) (by omega : z<i) (by omega : i≤L-1) bad
      have conn := pay z (L-z) zL (by omega)
      rw [chainRead_zero_at (i:=z) le_rfl (by omega) z0,
        chainRead_zero_at (i:=z) le_rfl (by omega) z0,mul_zero,zero_add,mul_zero] at conn
      exact right conn
    exact (chainRead_live (k:=L) (j:=0) (fun i lo hi=>all i (by omega))
      (by simpa only [Nat.zero_add] using e)) pen
  have topZero : chainRead α γ (L+1) 0=0 := chainRead_zero_at (i:=L) (by omega) (by omega) stop
  obtain ⟨q,ql,qh,qLive⟩:=live
  have qL : q≤L := by
    by_contra no
    have qEq : q=L+1 := by omega
    exact qLive (qEq.symm ▸ topZero)
  let n := Nat.findGreatest (fun i=>chainRead α γ i 0≠0) L
  have nL : n≤L := Nat.findGreatest_le _
  have npos : 1≤n := le_trans ql (Nat.le_findGreatest (P:=fun i=>chainRead α γ i 0≠0) qL qLive)
  have readN : chainRead α γ n 0≠0 := Nat.findGreatest_spec (P:=fun i=>chainRead α γ i 0≠0) qL qLive
  have next : chainRead α γ (n+1) 0=0 := by
    by_cases e : n=L
    · rwa [e]
    · by_contra nz
      exact Nat.findGreatest_is_greatest (P:=fun i=>chainRead α γ i 0≠0) (by omega : n<n+1) (by omega : n+1≤L) nz
  have α0 : α 0≠0 := (chainRead_nonzero readN).1 0 le_rfl (by omega)
  have γn : γ n≠0 := by simpa only [Nat.zero_add] using (chainRead_nonzero readN).2
  have nex1 : chainRead α γ n 1=0 := (mul_eq_zero.mp next).resolve_left α0
  have e := pay 0 n (by omega) (by omega)
  rw [nex1,next,add_zero,mul_zero] at e
  have y0 := (mul_eq_zero.mp e).resolve_right readN
  let r := Nat.findGreatest (fun i=>γ i≠0) L
  have rL : r≤L := Nat.findGreatest_le _
  have rpos : 1≤r := le_trans npos (Nat.le_findGreatest (P:=fun i=>γ i≠0) nL γn)
  have γr : γ r≠0 := Nat.findGreatest_spec (P:=fun i=>γ i≠0) nL γn
  have yr : y r=0 := by
    by_cases e : r=L
    · rw [e]
      rw [stop,zero_mul] at endWord
      exact (mul_eq_zero.mp endWord).resolve_right (e ▸ γr)
    · have gz : γ (r+1)=0 := by
        by_contra nz
        exact Nat.findGreatest_is_greatest (P:=fun i=>γ i≠0) (by omega : r<r+1) (by omega : r+1≤L) nz
      have g := pay r 0 (by omega) (by omega)
      simp only [chainRead,gz,mul_zero,add_zero] at g
      exact (mul_eq_zero.mp g).resolve_right γr
  have paradox := distinct 0 r (by omega) rL (y0.trans yr.symm)
  omega

end
end RKResearch.Certified.Graded.ERK11BudgetFive
