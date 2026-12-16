module

public import RKCert.ReviewedNative.Chronological.DIRKWordTwoSlackLedger
public import RKCert.ReviewedNative.Chronological.AnchoredTwoShortExit
public import RKCert.ReviewedNative.Chronological.AnchoredSecondDeficientExit
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Lean.Elab.Tactic.Omega

public section

/-! # Both high two-slack DIRK allocations are excluded -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse RKResearch

universe u

set_option maxHeartbeats 2200000

/-- Both actual state geometries remaining at the exact two-slack
width are excluded over an algebraically closed field. The field
units are those already paid by the word-order ledger. -/
theorem dirk_two_slack_last_exits_alg_closed (K : Type u) [Field K] [IsAlgClosed K] :
    DirkTwoSlackLastExits K := by
  intro d g P large width anchor origin allUnits top tri remain
  let T := P.bandTransport.vecMulLinear
  let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
  let Y := C ⊓ annih P.W
  let e := rowEnd T Y
  let a := e (g-1)+1
  let b := e g
  let p := b+1
  let c := e (g+1)
  have next : p=b+1 := rfl
  change a=g*g+g+1 ∧ c=g*g+5*g ∧ rowIngress T 0 a b=g ∧
    ((rowIngress T 0 p c=g ∧ b+1=a+2*g ∧ c+1=p+2*g) ∨
     (rowIngress T 0 p c=g-1 ∧ b=a+2*g ∧ c+2=p+2*g)) at remain
  have near := width.ge
  have flag := P.anchored_rows (e := 0) tri origin top
  have gs : g-1+1=g := Nat.sub_add_cancel (by omega)
  have first := (flag.weak_two_slack (by omega : g-1<2*g) near).1
  have segment₁ := flag.weak_block first
  rw [gs] at first segment₁
  have second := (flag.weak_two_slack (by omega : g<2*g) near).1
  have segment₂ := flag.weak_block second
  have ab : a≤b := first
  have bp : b≤p := Nat.le_succ _
  have pc : p≤c := second
  have last : c≤d+1 := rowEnd_le _
  have a₀ : 0<a := Nat.succ_pos _
  have flat₁ : rowLevel T Y 0 a=rowLevel T Y 0 b := segment₁.1.trans segment₁.2.1.symm
  have flat₂ : rowLevel T Y 0 p=rowLevel T Y 0 c := segment₂.1.trans segment₂.2.1.symm
  have units (k : ℕ) (k₀ : 0<k) (kd : k≤d) : (k:K)≠0 := allUnits k k₀ (by omega)
  have twice : ∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0 := by
    rw [← width,Nat.add_sub_cancel]
    exact allUnits
  rcases remain with ⟨_,terminal,paid,⟨v,short₁,short₂⟩|⟨v,full,short₂⟩⟩
  · exact P.anchored_two_short_no_bank anchor origin units top tri large near
      a₀ ab bp pc last terminal (by omega) (by omega) flat₁ flat₂ paid.ge v.ge (Or.inl twice)
  · exact P.anchored_second_deficient_no_bank anchor origin units top tri large near
      a₀ ab bp pc last terminal full (by omega) flat₁ flat₂ paid.ge v.le (Or.inl twice)

private theorem dirk_word_stage_bound_of_alg_closed
    {R : Type u} [CommRing R] [Nontrivial R] {s p q : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b)
    (bound : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (B : Matrix (Fin s) (Fin s) K) (c : Fin s → K), B.IsLowerTriangular → HasACWordOrder p B c → q≤s) :
    q≤s := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let K := AlgebraicClosure (R ⧸ I)
  let f : R →+* K := (algebraMap (R ⧸ I) K).comp (Ideal.Quotient.mk I)
  have tri : (A.map f).IsLowerTriangular := by
    intro i j lt
    change f (A i j)=0
    rw [ha lt,map_zero]
  exact bound K (A.map f) (f ∘ b) tri (ho.map f)

/-- A lower triangular coefficient matrix satisfying all affine and
clock word conditions through order 256 has at least 1,344 stages.
This does not assume the separate grade-eighteen third gain. -/
theorem dirk_word_order256_stages_of_two_slack_high
    {R : Type u} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder 256 A b) : 1344≤s := by
  refine dirk_word_stage_bound_of_alg_closed ha ho ?_
  intro K _ _ B c tri hoK
  have h := dirk_two_sided_stages_field_of_two_slack_high tri hoK (by decide) 7 (dirk_two_slack_last_exits_alg_closed K)
  change 129+dirkTwoSlackHighWordCharge 7 128+dirkTwoSlackHighWordCharge 7 127≤s at h
  rwa [dirk_two_slack_high_word_charge_order256.2.2] at h

/-- The general two-slack ledger over nonzero commutative rings. The
supported large-gain allocations are already closed; only the
grade-eighteen rule is supplied, over algebraically closed fields. -/
theorem dirk_two_sided_stages_of_third_gain18_rule
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 12 ≤ p) (m : ℕ)
    (third : ∀ (K : Type u) [Field K] [IsAlgClosed K], DirkThirdGain18Rule K) :
    (p+1)/2+1+dirkTwoSlackWordCharge m (p/2)+dirkTwoSlackWordCharge m ((p-1)/2) ≤ s := by
  refine dirk_word_stage_bound_of_alg_closed ha ho ?_
  intro K _ _ B c tri hoK
  exact dirk_two_sided_stages_field_of_two_slack_rules tri hoK hp m (third K)
    (dirk_two_slack_last_exits_alg_closed K)

/-- Only the independent grade-eighteen third-rank gain remains
as a condition for the 1,350 stage word bound. It is sufficient to
prove that rule over algebraically closed fields. -/
theorem dirk_word_order256_stages_of_third_gain18_rule
    {R : Type u} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder 256 A b)
    (third : ∀ (K : Type u) [Field K] [IsAlgClosed K], DirkThirdGain18Rule K) : 1350≤s := by
  have h := dirk_two_sided_stages_of_third_gain18_rule ha ho (by decide) 7 third
  change 129+dirkTwoSlackWordCharge 7 128+dirkTwoSlackWordCharge 7 127≤s at h
  rwa [dirk_two_slack_word_charge_order256.2.2] at h

end RKResearch.Certified.Graded.Chronological
