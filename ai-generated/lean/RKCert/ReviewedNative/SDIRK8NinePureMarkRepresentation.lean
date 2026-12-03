module

public import RKCert.ReviewedNative.MarkedQuadratureReflection
public import RKCert.ReviewedNative.SDIRK8SignedQuadraticTransfer
import Mathlib.Tactic.Ring

@[expose] public section

/-! Original first and squared quadratic marks, including their
signed orientation obtained only through an actual detected ordinary
quadratic. There is no normalization by an output weight. -/
namespace RKResearch.Certified.Graded.DepthNine
open MarkedQuadrature CubicReads RearRead
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

omit [CharZero K] in
theorem pure_mark_paid (o : HasOrder 8 A b) {q : Fin s→K} (hq : q∈zeroSpace A 2) :
    Paid b (nodes A) q := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    exact (ScaledNodalQuadrature.moment o.hasQuadratureOrder (show k<8 by omega)).symm
  · intro k hk
    have z:=probe_zeroSpace o (by omega : k+2+1≤8) hq
    change (∑i,(b i*nodes A i^k)*q i)=0 at z
    change (∑i,(b i*q i)*nodes A i^k)=0
    calc
      _=∑i,(b i*nodes A i^k)*q i:=Finset.sum_congr rfl (fun _ _=>mul_right_comm _ _ _)
      _=0:=z
  · intro k hk
    have z:=probe_zeroSpace o (by omega : k+(2+2)+1≤8) (zeroSpace_mul hq hq)
    change (∑i,(b i*nodes A i^k)*(q i*q i))=0 at z
    change (∑i,(b i*(q i*q i))*nodes A i^k)=0
    calc
      _=∑i,(b i*nodes A i^k)*(q i*q i):=Finset.sum_congr rfl (fun _ _=>mul_right_comm _ _ _)
      _=0:=z

omit [CharZero K] in
theorem ordinary_quadratic_paid (o : HasOrder 8 A b) :
    Paid b (nodes A) (D2 A) := pure_mark_paid o (monomialStageDefect_mem A 1)

theorem detected_signed_mark {g : K} (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) {j : Fin s} (sink : Sink A j) (live : b*D2 A≠0) :
    ∃q : Fin s→K,Paid b (1-nodes A) q ∧ b*q=signedSecond A b := by
  obtain ⟨a,ha⟩:=weighted_quadratic_line o w lo ng hd sink
  have na : a≠0:=by
    intro zero
    apply live
    funext i
    simpa only [zero,zero_mul,Pi.mul_apply,Pi.zero_apply] using ha i
  refine ⟨a⁻¹ • D2 A,(pure_mark_paid o ((zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1))).reflect,?_⟩
  funext i
  change b i*(a⁻¹*D2 A i)=signedSecond A b i
  calc
    _=a⁻¹*(b i*D2 A i):=by ring
    _=signedSecond A b i:=by rw [ha i,←mul_assoc,inv_mul_cancel₀ na,one_mul]

end RKResearch.Certified.Graded.DepthNine
