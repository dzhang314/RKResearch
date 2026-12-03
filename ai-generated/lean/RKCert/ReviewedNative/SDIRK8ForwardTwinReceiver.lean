module

public import RKCert.ReviewedNative.SDIRK8ForwardTwinQuartic
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open RearRead CubicReads
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g a c p q r : K}
variable {z u v k i : Fin (s+1)}

/-- The receiver's shift is forced by an actual single carrier tap;
neither that carrier's abscissa shift nor any output weight is inverted. -/
theorem next_shift (W : TwinWindow (hop A g) z u v k a c p q r)
    (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ j,A j j=g) (h0 : shift A g z=0) (hu : shift A g u≠0) (hv : shift A g v≠0)
    (dif : shift A g u≠shift A g v) (feed : q≠0 ∨ r≠0) {t : K} (nt : t≠0)
    (read : ∀ w : Fin (s+1)→K,w z=0 → w u=0 → w v=0 → hop A g w i=t*w k) :
    2*shift A g i=3*shift A g k := by
  let h:=shift A g
  let M:=hop A g
  let H:=mark A g
  let T:=M h k
  let Q:=M (h^2) k
  have z0 : h z=0:=h0
  obtain ⟨nzT,c3⟩:=twin_reads W h0 hu hv dif feed (by norm_num)
    (recenter A g (physical_identities o width low g nz hd).2)
  change T≠0 at nzT
  change 2*Q=h k*T at c3
  have c4:=congrFun (global_fourth W o width low nz hd h0 hu hv dif feed) i
  change 2*M (H (M h)) i-M (M (H h)) i-h i*M (M h) i=0 at c4
  have mh (x : Fin (s+1)→K) (xz : x z=0) : M x z=0 ∧ M x u=0 ∧ M x v=0:=by
    exact ⟨W.at0 _,by rw [W.left,xz,mul_zero],by rw [W.right,xz,mul_zero]⟩
  obtain ⟨mz,mu,mv⟩:=mh h z0
  have hz (x : Fin (s+1)→K) (j : Fin (s+1)) (xj : x j=0) : H x j=0:=by
    change h j*x j=0
    rw [xj,mul_zero]
  obtain ⟨qz,qu,qv⟩:=mh (H h) (hz h z z0)
  rw [read _ (hz _ z mz) (hz _ u mu) (hz _ v mv),read _ qz qu qv,read _ mz mu mv] at c4
  have hh : H h=h^2:=by ext j;change h j*h j=(h j)^2;rw [pow_two]
  rw [hh] at c4
  change 2*(t*(h k*T))-t*Q-h i*(t*T)=0 at c4
  apply mul_right_cancel₀ (mul_ne_zero nt nzT)
  linear_combination -2*c4-t*c3

end RKResearch.Certified.Graded.FrontRead
