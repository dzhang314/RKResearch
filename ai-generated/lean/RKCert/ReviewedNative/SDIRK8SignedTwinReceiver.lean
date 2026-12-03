module

public import RKCert.ReviewedNative.SDIRK8SignedTwinQuartic
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead.TwinWindow
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g a c p q r : K}
variable {z u v k i : Fin s}

/-- A nonzero feed from the single fourth head forces the receiving
clock. The receiver's own weight and the fourth head's shift need not
be nonzero. The skipped terminal/donor feeds are kept. -/
theorem next_shift (W : TwinWindow (reverseStep A g) z u v k a c p q r)
    (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ l,A l l=g) (h0 : rearShift A g z=0) (bu : b u≠0) (bv : b v≠0) (bz : b z≠0)
    (ru : rearShift A g u≠0) (rv : rearShift A g v≠0) (rs : rearShift A g u≠rearShift A g v)
    (feed : q≠0 ∨ r≠0) {t : K} (nt : t≠0)
    (read : ∀ x : Fin s→K,x z=0 → x u=0 → x v=0 → reverseStep A g x i=t*x k) :
    2*rearShift A g i=3*rearShift A g k := by
  let M:=reverseStep A g
  let H:=reverseMark A g
  let f:=rearShift A g
  let T:=M (M b) k
  let Q:=M (H (H b)) k
  have d1 : M b=H b:=actual_first_signed o width low g nz hd
  have d3:=actual_signed_cubic o width low g nz hd
  have active : T≠0:=W.active_pivot h0 ru rv rs bu bv feed d1 d3
  have e2 : 2*Q=f k*T:=W.twice_read h0 d1 d3
  have e4:=congrFun (W.global_fourth o width low nz hd h0 bu bv bz ru rv rs feed) i
  change 2*M (H (M (M b))) i-M (M (H (M b))) i-f i*M (M (M b)) i=0 at e4
  have kill (x : Fin s→K) (z0 : x z=0) : M x z=0 ∧ M x u=0 ∧ M x v=0:=by
    exact ⟨W.at0 _,by rw [W.left,z0,mul_zero],by rw [W.right,z0,mul_zero]⟩
  obtain ⟨mz,mu,mv⟩:=kill (M b) (W.at0 _)
  have hz (x : Fin s→K) (j : Fin s) (v0 : x j=0) : H x j=0:=by change f j*x j=0;rw [v0,mul_zero]
  obtain ⟨qz,qu,qv⟩:=kill (H (M b)) (hz (M b) z (W.at0 _))
  rw [read _ (hz _ z mz) (hz _ u mu) (hz _ v mv),read _ qz qu qv,read _ mz mu mv] at e4
  have qq : M (H (M b)) k=Q:=by rw [d1]
  rw [qq] at e4
  change 2*(t*(f k*T))-t*Q-f i*(t*T)=0 at e4
  apply mul_right_cancel₀ (mul_ne_zero nt active)
  linear_combination -2*e4-t*e2

end RKResearch.Certified.Graded.RearRead.TwinWindow
