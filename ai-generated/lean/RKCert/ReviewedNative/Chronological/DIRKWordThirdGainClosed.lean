module

public import RKCert.ReviewedNative.Chronological.DIRKWordTwoSlackClosed
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainCuts
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainTwoShort
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainSecondDeficient
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainFirstDeficientExit
import Lean.Elab.Tactic.Omega

public section

/-! # The grade-eighteen third rank gain and the two-sided count -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse RKResearch

universe u

set_option maxHeartbeats 1800000

/-- Every genuine seventeen-input band over an algebraically
closed field has the third rank gain. The word ledger pays all
casts already, including the scalar suffix. -/
theorem dirk_third_gain18_rule_alg_closed (K : Type u) [Field K] [IsAlgClosed K] :
    DirkThirdGain18Rule K := by
  intro units g P tri origin first top
  by_contra! small
  let Q : ResidualBand K 17 2 :=
    ⟨P.h,P.x,P.B,P.W,P.rank.trans (by omega),P.independent,P.clockDefect,P.primDefect⟩
  let j : Fin 17 := 0
  have base : j.castSucc=(0 : Fin (17+1)) := Fin.ext rfl
  have anchor := origin _ (P.clockDefect j)
  change ((j.val+1:ℕ):K)*P.h 0 j.succ-P.x 0*P.h 0 j.castSucc=0 at anchor
  rw [first j.succ,first j.castSucc,ite_eq_right (Fin.succ_ne_zero j),ite_eq_left base,
    mul_zero,mul_one,zero_sub,neg_eq_zero] at anchor
  have tr (i j : Fin 18) (h : i.val<j.val) : Q.B i j=0 := tri i j (by simpa only [Nat.add_zero] using h)
  have u17 (n : ℕ) (p : 0<n) (b : n≤17) : (n:K)≠0 := units n p (by omega)
  let T := Q.bandTransport.vecMulLinear
  let C := (annih Q.primitiveSpace).map Q.primitiveMatrix.vecMulLinear
  let Y := C ⊓ annih Q.W
  let e := rowEnd T Y
  let a := e 1+1
  let b := e 2
  let p := b+1
  let c := e 3
  have next : p=b+1 := rfl
  have rem := Q.anchored_third_gain_remaining_cases anchor origin u17 top tr
  change rowIngress T 0 a b<2 ∨
    (a=7 ∧ c=14 ∧ 2≤rowIngress T 0 a b ∧
     ((rowIngress T 0 p c=2 ∧ b=a+3 ∧ c=p+3) ∨
      (rowIngress T 0 p c=1 ∧ b=a+4 ∧ c=p+2))) at rem
  rcases rem with short|⟨ha,hc,paid,rem⟩
  · exact Q.anchored_third_gain_first_deficient_no_bank anchor origin units top tr short
  let flag := Q.anchored_rows (e := 0) tr origin top
  have ne : 2*2*2+5*2≤17+1 := by decide
  have ab : a≤b := (flag.weak_two_slack (by decide : 1<2*2) ne).1
  have bp : b≤p := Nat.le_succ _
  have pc : p≤c := (flag.weak_two_slack (by decide : 2<2*2) ne).1
  have flat₁ : rowLevel T Y 0 a=rowLevel T Y 0 b :=
    (flag.weak_block ab).1.trans (flag.weak_block ab).2.1.symm
  have flat₂ : rowLevel T Y 0 p=rowLevel T Y 0 c :=
    (flag.weak_block pc).1.trans (flag.weak_block pc).2.1.symm
  rcases rem with ⟨v,w₁,_⟩|⟨v,w₁,w₂⟩
  · have hb : b=10 := w₁.trans (congrArg (fun n : ℕ => n+3) ha)
    have hp : p=11 := next.trans (congrArg (fun n : ℕ => n+1) hb)
    rw [ha,hb] at flat₁ paid
    rw [hp,hc] at flat₂ v
    exact Q.anchored_third_gain_two_short_no_bank anchor origin units top tr flat₁ flat₂ paid v.ge
  · exact Q.anchored_third_gain_second_deficient_no_bank anchor origin units top tr
      (Nat.succ_pos _) ab bp pc hc w₁ w₂ flat₁ flat₂ paid v.le

/-- The unconditional two-slack stage bound at any word order at
least twelve. On each flag `m` is the number of layers included, so
any `m` at least the number of active layers gives the full charge. -/
theorem dirk_two_sided_stages_with_native_two_slack
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 12 ≤ p) (m : ℕ) :
    (p+1)/2+1+dirkTwoSlackWordCharge m (p/2)+dirkTwoSlackWordCharge m ((p-1)/2) ≤ s :=
  dirk_two_sided_stages_of_third_gain18_rule ha ho hp m dirk_third_gain18_rule_alg_closed

/-- A lower triangular coefficient matrix satisfying the affine
and clock word conditions through order 256 has at least 1,350
stages over every nonzero commutative unital ring. -/
theorem dirk_word_order256_stages_of_two_slack
    {R : Type u} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder 256 A b) : 1350≤s := by
  have h := dirk_two_sided_stages_with_native_two_slack ha ho (by decide) 7
  change 129+dirkTwoSlackWordCharge 7 128+dirkTwoSlackWordCharge 7 127≤s at h
  rwa [dirk_two_slack_word_charge_order256.2.2] at h

end RKResearch.Certified.Graded.Chronological
