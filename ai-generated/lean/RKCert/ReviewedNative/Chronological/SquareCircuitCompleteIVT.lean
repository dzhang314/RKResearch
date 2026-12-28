module

public import RKCert.ReviewedNative.Chronological.SquareCircuitRoots
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-! A short algebraic proof of polynomial IVT for conditionally complete
ordered fields, so the local construction need not import analysis. -/
namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
variable {K : Type*} [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]

theorem abs_eval_bound (Q : K[X]) (y R : K) (hy : abs y≤R) :
    abs (Q.eval y)≤∑ i∈Finset.range (Q.natDegree+1), abs (Q.coeff i)*R^i := by
  rw [eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _)

theorem polynomial_sign_neighborhood (P : K[X]) (x : K) (hne : P.eval x≠0) :
    ∃ e : K,0<e ∧ ∀ y, abs (y-x)<e → 0<P.eval x*P.eval y := by
  have hd : X-C x ∣ P-C (P.eval x) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨Q,hQ⟩:=hd
  let M : K := ∑ i∈Finset.range (Q.natDegree+1), abs (Q.coeff i)*(abs x+1)^i
  have hM : 0≤M := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [abs_nonneg x]) _)
  let e := min 1 (abs (P.eval x)/(M+1))
  have he : 0<e := lt_min zero_lt_one (div_pos (abs_pos.mpr hne) (by linarith))
  refine ⟨e,he,?_⟩
  intro y hy
  have hy1 : abs (y-x)<1 := hy.trans_le (min_le_left _ _)
  have hy2 : abs y≤abs x+1 := by
    have ha := abs_add_le (y-x) x
    rw [sub_add_cancel] at ha
    linarith
  have hq : abs (Q.eval y)≤M := abs_eval_bound Q y _ hy2
  have hE : P.eval y-P.eval x=(y-x)*Q.eval y := by
    have h := congrArg (eval y) hQ
    simpa only [eval_sub,eval_C,eval_mul,eval_X] using h
  have hsmall : abs (y-x)*(M+1)<abs (P.eval x) :=
    (lt_div_iff₀ (by linarith : 0<M+1)).mp (hy.trans_le (min_le_right _ _))
  have habs : abs (P.eval y-P.eval x)<abs (P.eval x) := by
    rw [hE,abs_mul]
    have h := mul_le_mul_of_nonneg_left hq (abs_nonneg (y-x))
    nlinarith [abs_nonneg (y-x)]
  rcases lt_or_gt_of_ne hne with hn|hp
  · rw [abs_of_neg hn] at habs
    have h := (le_abs_self (P.eval y-P.eval x)).trans_lt habs
    exact mul_pos_of_neg_of_neg hn (by linarith)
  · rw [abs_of_pos hp] at habs
    have h := (neg_le_abs (P.eval y-P.eval x)).trans_lt habs
    exact mul_pos hp (by linarith)

theorem complete_ivt_negpos (P : K[X]) {a b : K} (ab : a<b)
    (ha : P.eval a<0) (hb : 0<P.eval b) :
    ∃ x,a<x ∧ x<b ∧ P.eval x=0 := by
  let S : Set K := {x | a≤x ∧ x≤b ∧ P.eval x<0}
  have haS : a∈S := ⟨le_rfl,ab.le,ha⟩
  have hne : S.Nonempty := ⟨a,haS⟩
  have hbd : BddAbove S := ⟨b,fun x hx=>hx.2.1⟩
  let s := sSup S
  have has : a≤s := le_csSup hbd haS
  have hsb : s≤b := csSup_le hne (fun x hx=>hx.2.1)
  rcases lt_trichotomy (P.eval s) 0 with hn|hz|hp
  · have hslt : s<b := lt_of_le_of_ne hsb (fun h=>by rw [h] at hn; exact (not_lt_of_ge hb.le) hn)
    obtain ⟨e,he,hsign⟩:=polynomial_sign_neighborhood P s hn.ne
    have hmid : s<min b (s+e) := lt_min hslt (by linarith)
    let y := (s+min b (s+e))/2
    have hy0 : s<y := by dsimp [y]; linarith
    have hy1 : y<min b (s+e) := by dsimp [y]; linarith
    have hys : abs (y-s)<e := abs_lt.mpr ⟨by linarith,by linarith [hy1.trans_le (min_le_right _ _)]⟩
    have hpy : P.eval y<0 := neg_of_mul_pos_right (hsign y hys) hn.le
    have hyS : y∈S := ⟨has.trans hy0.le,hy1.le.trans (min_le_left _ _),hpy⟩
    exact (not_lt_of_ge (le_csSup hbd hyS) hy0).elim
  · refine ⟨s,lt_of_le_of_ne has ?_,lt_of_le_of_ne hsb ?_,hz⟩
    · intro h; rw [←h] at hz; exact ha.ne hz
    · intro h; rw [h] at hz; exact hb.ne' hz
  · obtain ⟨e,he,hsign⟩:=polynomial_sign_neighborhood P s hp.ne'
    obtain ⟨y,hyS,hy0⟩:=exists_lt_of_lt_csSup hne (show s-e<s by linarith)
    have hy1 := le_csSup hbd hyS
    have hys : abs (y-s)<e := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hpy := hsign y hys
    have hneg : P.eval y<0 := hyS.2.2
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le hneg.le) hpy).elim

theorem polynomialIVT_of_complete : PolynomialIVT K := by
  intro P a b ab sign
  have hne : P.eval a≠0 := by intro h; rw [h,zero_mul] at sign; exact lt_irrefl _ sign
  rcases lt_or_gt_of_ne hne with ha|ha
  · exact complete_ivt_negpos P ab ha (pos_of_mul_neg_right sign ha.le)
  · obtain ⟨x,hx0,hx1,hx⟩:=complete_ivt_negpos (-P) ab
      (by rw [eval_neg]; linarith)
      (by rw [eval_neg]; exact neg_pos.mpr (neg_of_mul_neg_right sign ha.le))
    exact ⟨x,hx0,hx1,by simpa using hx⟩

/-- Moenius' local square circuit, with a two-unit relaxation of the
sufficient dimension inequality. This proves the actual physical
circuit rather than only the intermediate state representation. -/
theorem exists_square_circuit_complete (N w d : ℕ)
    (hw : 0<w) (hd : 2≤d) (heven : 2∣d) (budget : N+w+d≤d*d+2) :
    let I := Coord (w+2*d-1) d
    ∃ clock : I→K, Function.Injective clock ∧ (∀ i,clock i≠0) ∧
      ∃ B : Matrix I I K, (∀ i j, i≤j→B i j=0) ∧
        ∃ E : K[X] →ₗ[K] (I→K), ∃ D : (I→K) →ₗ[K] K[X],
          ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
            D (matrixWord (Matrix.diagonal clock) B bs (E G)) =
              modelWord primitive (fun P=>X*P) bs G := by
  have hb : N+(w+2*d-1)≤d*d+d+1 := by omega
  have hwindow : w+2*d-1=w-1+2*d := by omega
  have hdegree : N+(w-1)≤d*(d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  obtain ⟨clock,distinct,nonzero,B,strict,E,D,hD⟩:=
    exists_square_circuit_ivt (K:=K) polynomialIVT_of_complete (d:=d) (W:=w+2*d-1)
      (N:=N) (n:=w-1) (by omega) heven hb hwindow hdegree
  exact ⟨clock,distinct,nonzero,B,strict,E,D,fun G hg bs hn=>hD G hg bs (by omega)⟩

end
end RKResearch.Certified.Graded.SquareCircuit
