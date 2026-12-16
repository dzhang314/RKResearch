module

public import RKCert.ReviewedNative.SDIRKFixedDepthRun
public import RKCert.ReviewedNative.SDIRKSelectivePins
public import RKCert.ReviewedNative.SDIRKMovingWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact odd order from the paid fixed-depth run -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments
open scoped Matrix

/-- Run to birth N−1, then use the genuine paid exact terminal
at order 2N+1. The terminal pays for its own full width. -/
def fixedDepthOddSeedWidth (L N : ℕ) : ℕ :=
  fixedDepthRunWidth L (2*fixedDepthIndex L+2) (N-1-fixedDepthIndex L)+(2*N+2)

/-- Exact odd rooted order, rather than merely ordinary order at
least 2N+1, on the actual paid fixed-depth tableau. The common
diagonal is literally one. P pays for the entry and any later
specified continuation; the seed target is 2N+1. -/
theorem exists_paidFixedDepthOddSeed_on_box {K : Type*} [Field K] (P L N : ℕ)
    (big : 10≤L) (entryRoom : 12*(L*L)≤P) (steady : fixedDepthFirstLoan L<N)
    (within : 2*N+1≤P) (paid : (P.factorial : K)≠0)
    (box : Finset K) (wide : 2*N+1+5*(L*L)<box.card) :
    ∃ (A : Matrix (Fin (fixedDepthOddSeedWidth L N)) (Fin (fixedDepthOddSeedWidth L N)) K)
      (b : Fin (fixedDepthOddSeedWidth L N) → K),
        A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder (2*N+1) A b ∧
          ¬HasOrder (2*N+2) A b := by
  let j := N-1-fixedDepthIndex L
  have starts : fixedDepthIndex L≤N-1 := by
    unfold fixedDepthFirstLoan at steady
    omega
  have finish : fixedDepthIndex L+j=N-1 := by dsimp [j]; omega
  have paidHere : ((2*N+1).factorial : K)≠0 := by
    obtain ⟨k,eq⟩ := Nat.factorial_dvd_factorial within
    intro zero
    exact paid (by rw [eq,Nat.cast_mul,zero,zero_mul])
  obtain ⟨E⟩ := exists_paidFixedDepthEntry (K:=K) P L big entryRoom paid
  obtain ⟨_,⟨S⟩⟩ := E.exists_paidRun j big (by rw [finish]; omega) steady.le within paid box wide
  have hold : HasOrder (2*N+1-2) S.A S.b := by
    rw [show 2*N+1-2=2*(fixedDepthIndex L+j)+1 by rw [finish]; omega]
    exact S.order
  exact exists_paidSelectiveReflectedLift (by omega) hold paidHere S.lower S.diagonal

private theorem fixedDepthEntryWidth_le {L : ℕ} (big : 10≤L) :
    fixedDepthBeforeWidth L+(2*fixedDepthIndex L+2)≤20*(L*L)*(L*L) := by
  let n := fixedDepthIndex L
  have large : 200≤n := by
    have square := Nat.mul_le_mul big big
    unfold n fixedDepthIndex
    omega
  have eq : movingExactWidth (2*n)=fixedDepthBeforeWidth L+2*n := by
    rw [movingExactWidth,ite_eq_left (by omega)]
    have mid : (2*n)/2=n := by omega
    rw [mid]
    rfl
  have receipt := movingExactWidth_le_scaled (2*n) (by omega)
  rw [eq] at receipt
  have root := Nat.mul_le_mul_left (2*n) (Nat.sqrt_le_self (2*n))
  have fill := Nat.mul_le_mul_right (2*n) (show 2400≤13*(2*n) by omega)
  have raw : fixedDepthBeforeWidth L≤4*(n*n) := by nlinarith only [receipt,root,fill]
  have init : 2*n+2≤n*n := by
    have size := Nat.mul_le_mul_right n (show 3≤n by omega)
    omega
  calc
    _ ≤ 5*(n*n) := by nlinarith only [raw,init]
    _ = _ := by unfold n fixedDepthIndex; ring

private theorem fixedDepthExtra_mass {L n : ℕ} (big : 10≤L) (start : fixedDepthIndex L≤n) :
    2*(L-1)*fixedDepthExtra L n ≤ 2*L*n +
      2*(L-1)*(fixedDepthSampleMarks L+3+(if n<fixedDepthFirstLoan L then fixedDepthFirstLoan L else 0)) := by
  let k := L-1
  have part := fixedDepthFresh_partition big start
  have npos : 0<n := by
    have sq := Nat.mul_le_mul big big
    unfold fixedDepthIndex at start
    omega
  have blend : k*n+n=L*n := by
    calc
      k*n+n = (k+1)*n := by rw [Nat.add_mul,Nat.one_mul]
      _ = L*n := by rw [show k+1=L by dsimp [k]; omega]
  have markPay : k*fixedDepthCopyMarks L n≤n+k := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_le_self (n+k-1) k).trans (Nat.sub_le _ _)
  change 2*k*fixedDepthExtra L n ≤ 2*L*n +
      2*k*(fixedDepthSampleMarks L+3+(if n<fixedDepthFirstLoan L then fixedDepthFirstLoan L else 0))
  by_cases warm : n<fixedDepthFirstLoan L
  · have no : fixedDepthCopyDemand L n=0 := by simp [fixedDepthCopyDemand,warm]
    have eq : fixedDepthExtra L n=2*n+2 := by
      unfold fixedDepthExtra
      omega
    have age := Nat.mul_le_mul_left k warm.le
    have base := Nat.mul_le_mul_left k (show 2≤fixedDepthSampleMarks L+3 by omega)
    rw [eq,ite_eq_left warm]
    nlinarith only [age,base,blend, npos]
  · have ready := fixedDepthFresh_eq_of_steady big (Nat.le_of_not_gt warm)
    have eq : fixedDepthExtra L n=n+fixedDepthCopyMarks L n+fixedDepthSampleMarks L+2 := by
      unfold fixedDepthExtra
      omega
    rw [eq,ite_eq_right warm]
    nlinarith only [markPay,blend]


private theorem fixedDepthRun_mass {L : ℕ} (j : ℕ) (big : 10≤L) :
    2*(L-1)*fixedDepthRunWidth L (2*fixedDepthIndex L+2) j ≤
      L*(fixedDepthIndex L+j)*(fixedDepthIndex L+j+1)+
        2*(L-1)*(fixedDepthBeforeWidth L+(2*fixedDepthIndex L+2)+
          (fixedDepthSampleMarks L+3)*j+min j (L-1)*fixedDepthFirstLoan L) := by
  induction j with
  | zero => simp [fixedDepthRunWidth]
  | succ j ih =>
    let k := L-1
    let m := fixedDepthIndex L+j
    let first := fixedDepthFirstLoan L
    let charge := if m+1<first then first else 0
    have start : fixedDepthIndex L≤m+1 := by dsimp [m]; omega
    have step : 2*k*fixedDepthExtra L (m+1) ≤
        2*L*(m+1)+2*k*(fixedDepthSampleMarks L+3+charge) :=
      fixedDepthExtra_mass big start
    have warm : min j k*first+charge≤min (j+1) k*first := by
      dsimp only [charge]
      by_cases early : m+1<first
      · have inside : j+1≤k := by dsimp [m,first,fixedDepthFirstLoan,k] at *; omega
        rw [ite_eq_left early,min_eq_left (Nat.le_of_succ_le inside),min_eq_left inside,
          Nat.add_mul,Nat.one_mul]
      · rw [ite_eq_right early,Nat.add_zero]
        exact Nat.mul_le_mul_right first (min_le_min (Nat.le_succ j) le_rfl)
    have count : (fixedDepthSampleMarks L+3)*j+min j k*first+
          (fixedDepthSampleMarks L+3+charge) ≤
        (fixedDepthSampleMarks L+3)*(j+1)+min (j+1) k*first := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have extra := Nat.mul_le_mul_left (2*k)
      (Nat.add_le_add_left count (fixedDepthBeforeWidth L+(2*fixedDepthIndex L+2)))
    change 2*k*(fixedDepthRunWidth L (2*fixedDepthIndex L+2) j+fixedDepthExtra L (m+1)) ≤
      L*(m+1)*(m+1+1)+
        2*k*(fixedDepthBeforeWidth L+(2*fixedDepthIndex L+2)+
          (fixedDepthSampleMarks L+3)*(j+1)+min (j+1) k*first)
    have before : 2*k*fixedDepthRunWidth L (2*fixedDepthIndex L+2) j ≤
        L*m*(m+1)+2*k*(fixedDepthBeforeWidth L+(2*fixedDepthIndex L+2)+
          (fixedDepthSampleMarks L+3)*j+min j k*first) := ih
    nlinarith only [before,step,extra]

/-- A scaled integer width bound for the realized fixed-depth run.
The order-specific entry and warmup are paid in the L^4 term. -/
theorem fixedDepthRunWidth_entry_scaled {L : ℕ} (j : ℕ) (big : 10≤L) :
    2*(L-1)*fixedDepthRunWidth L (2*fixedDepthIndex L+2) j ≤
      L*(fixedDepthIndex L+j)*(fixedDepthIndex L+j+1)+
        2*(L-1)*((2*L+7)*(fixedDepthIndex L+j)+24*(L*L)*(L*L)) := by
  have entry := fixedDepthEntryWidth_le big
  have kCap : L-1≤L*L := (Nat.sub_le _ _).trans (Nat.le_mul_self L)
  have fCap : fixedDepthFirstLoan L≤3*(L*L) := by
    unfold fixedDepthFirstLoan fixedDepthIndex
    omega
  have warm : min j (L-1)*fixedDepthFirstLoan L≤3*(L*L)*(L*L) :=
    ((Nat.mul_le_mul_right _ (min_le_right j (L-1))).trans
      (Nat.mul_le_mul kCap fCap)).trans_eq (by ring)
  have head : (fixedDepthSampleMarks L+3)*j≤(2*L+7)*(fixedDepthIndex L+j) := by
    rw [show fixedDepthSampleMarks L+3=2*L+7 by unfold fixedDepthSampleMarks; omega]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have combined : fixedDepthBeforeWidth L+(2*fixedDepthIndex L+2)+
        (fixedDepthSampleMarks L+3)*j+min j (L-1)*fixedDepthFirstLoan L ≤
      (2*L+7)*(fixedDepthIndex L+j)+24*(L*L)*(L*L) := by
    nlinarith only [entry,warm,head]
  exact (fixedDepthRun_mass j big).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ combined) _)

/-- The exact odd seed has explicit run-and-terminal width; dividing
this scaled bound by 2(L−1) gives the leading 1/8 with the usual
fixed-depth (O(N^2/L+NL+L^4)) charges. -/
theorem fixedDepthOddSeedWidth_le_scaled {L N : ℕ} (big : 10≤L) (steady : fixedDepthFirstLoan L<N) :
    2*(L-1)*fixedDepthOddSeedWidth L N ≤
      L*N*(N+1)+2*(L-1)*((2*L+7)*N+24*(L*L)*(L*L)+(2*N+2)) := by
  let j := N-1-fixedDepthIndex L
  have old : fixedDepthIndex L+j=N-1 := by
    unfold fixedDepthFirstLoan at steady
    dsimp [j]
    omega
  have initial := fixedDepthRunWidth_entry_scaled j big
  rw [old] at initial
  have tri : L*(N-1)*(N-1+1)≤L*N*(N+1) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left L
      (Nat.mul_le_mul (Nat.sub_le N 1) (show N-1+1≤N+1 by omega))
  have head : (2*L+7)*(N-1)≤(2*L+7)*N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have bigger : 2*(L-1)*((2*L+7)*(N-1)+24*(L*L)*(L*L)) ≤
      2*(L-1)*((2*L+7)*N+24*(L*L)*(L*L)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right head _)
  unfold fixedDepthOddSeedWidth
  nlinarith only [initial,tri,bigger]


/-- The tail consists of 3L² paid selective lifts, each adding two
orders, to a genuine exact odd seed. -/
def fixedDepthOddExtendedWidth (L N : ℕ) : ℕ :=
  fixedDepthOddSeedWidth L N+3*(L*L)*(2*N+1+3*(L*L)+2)

/-- The paid target grid itself is enough for the lower odd seed's
clock choices. No extra ambient field-size hypothesis is needed
to extend that seed to the displayed target. -/
theorem exists_paidFixedDepthOddExtension {K : Type*} [Field K] (L N : ℕ)
    (big : 10≤L) (steady : fixedDepthFirstLoan L<N)
    (entryRoom : 12*(L*L)≤2*N+1+6*(L*L))
    (paid : ((2*N+1+6*(L*L)).factorial : K)≠0) :
    ∃ (A : Matrix (Fin (fixedDepthOddExtendedWidth L N)) (Fin (fixedDepthOddExtendedWidth L N)) K)
      (b : Fin (fixedDepthOddExtendedWidth L N) → K),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder (2*N+1+6*(L*L)) A b ∧
        ¬HasOrder (2*N+1+6*(L*L)+1) A b := by
  classical
  let P := 2*N+1+6*(L*L)
  let box := (Finset.univ : Finset (Fin (P+1))).image (reflectedSite (1 : K))
  have distinct : Function.Injective (reflectedSite (a:=P+1) (1 : K)) :=
    reflectedSite_injective_of_paid_casts_up_to 1 one_ne_zero (by dsimp [P]; omega) le_rfl
      (fun _ pos cap => natCast_ne_zero_of_paid_factorial paid pos cap)
  have card : box.card=P+1 := by simp [box,Finset.card_image_of_injective _ distinct]
  have wide : 2*N+1+5*(L*L)<box.card := by rw [card]; dsimp [P]; omega
  have within : 2*N+1≤P := by dsimp [P]; omega
  obtain ⟨A,b,lower,diagonal,order,exactOrder⟩ :=
    exists_paidFixedDepthOddSeed_on_box P L N big entryRoom steady within paid box wide
  have orders : (2*N+1)+2*(3*(L*L))=2*N+1+6*(L*L) := by ring
  have tailPaid : (((2*N+1)+2*(3*(L*L))).factorial : K)≠0 := by rwa [orders]
  have tail := exists_paidSelectiveReflectedExtension (show 0<2*N+1 by omega)
    order exactOrder lower diagonal (3*(L*L)) tailPaid
  rw [orders] at tail
  exact tail


/-- The same coarse run bound with the exact selective tail count. -/
theorem fixedDepthOddExtendedWidth_le_scaled {L N : ℕ}
    (big : 10≤L) (steady : fixedDepthFirstLoan L<N) :
    2*(L-1)*fixedDepthOddExtendedWidth L N ≤
      L*N*(N+1)+2*(L-1)*((2*L+7)*N+24*(L*L)*(L*L)+(2*N+2)+3*(L*L)*(2*N+1+3*(L*L)+2)) := by
  rw [fixedDepthOddExtendedWidth,Nat.mul_add]
  have bound := Nat.add_le_add_right (fixedDepthOddSeedWidth_le_scaled big steady)
    (2*(L-1)*(3*(L*L)*(2*N+1+3*(L*L)+2)))
  exact bound.trans_eq (by ring)

end RKResearch.Certified.SDIRKReusableCohorts
