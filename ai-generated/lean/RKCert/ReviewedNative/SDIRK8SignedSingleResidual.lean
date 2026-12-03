module

public import RKCert.ReviewedNative.SDIRK8SignedSingleFeed
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! The signed single-carrier law keeps an individually zero carrier
weight and the physical sink-skipping tap. No reverse tableau is formed. -/
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
variable {I K : Type*} [Fintype I] [Field K]

theorem second_recenter (A : Matrix I I K) (b : I→K) (g : K) (i : I)
    (d1 : reverseStep A g b=reverseMark A g b) :
    signedSecond A b i=2*reverseStep A g (reverseMark A g b) i+
      headBeta g (rearShift A g i)*b i := by
  have sm (w : I→K) : reverseStep A 0 w=reverseStep A g w+g • w:=by
    ext j
    simp only [step_at,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have sh (w : I→K) : reverseMark A 0 w=reverseMark A g w+g • w:=by
    ext j
    simp only [mark_at,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  simp only [signedSecond,sm,sh,map_add,map_smul,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  rw [d1]
  simp only [mark_at,rearShift,headBeta]
  ring

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

omit [CharZero K] in
theorem signed_fifth_read (all : ∀ i,D.active i) {z u k : Fin s} (seven : D.Alone 7 z)
    (six : D.Alone 6 u) (five : D.level k=5) (w : Fin s→K) :
    reverseStep A g w k=edgeMatrix A g z k*w z+edgeMatrix A g u k*w u := by
  have zu : z≠u:=fun eq=>by have h:=congrArg D.level eq;rw [seven.2.1,six.2.1] at h;contradiction
  have inside (j : Fin s) (lt : D.level k<D.level j) (_wj : w j≠0) : j∈({z,u}:Finset (Fin s)):=by
    have ub:=D.bound j (all j)
    by_cases l : D.level j=7
    · simp [seven.2.2 j (all j) l]
    · simp [six.2.2 j (all j) (by omega)]
  rw [sum_tail_only D all _ inside]
  simp [zu]

theorem signed_feed_residual (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ j,A j j=g) {z u k : Fin s} (seven : D.Alone 7 z) (six : D.Alone 6 u)
    (five : D.level k=5) (tap : edgeMatrix A g u k≠0) :
    let t:=rearShift A g u
    let v:=edgeMatrix A g u k*b u
    v*(4*t*g^2-headBeta g t*(2*g-t))=2*g^2*t*(3*t-2*g)*b k := by
  let t:=rearShift A g u
  let p:=edgeMatrix A g z k
  let q:=edgeMatrix A g u k
  let B:=headBeta g t
  let M:=reverseStep A g
  let H:=reverseMark A g
  have all:=cover_full o width low nz hd D
  have sink:=top_sink D all seven.2.1
  have sole:=before_top_only o width low nz hd D all seven six.2.1
  have h0 : rearShift A g z=0:=by unfold rearShift;rw [(sink_data o width low g nz hd sink).2,sub_self]
  have z0 (w : Fin s→K) : H w z=0:=by change rearShift A g z*w z=0;rw [h0,zero_mul]
  have hu : t≠0:=(neighbor_live o width low g nz hd sink sole).1
  have hk : rearShift A g k=2*t:=fifth_feed_clock o width low nz hd seven six five tap
  have input (x : Fin s→K) : M x k=p*x z+q*x u:=signed_fifth_read all seven six five x
  have first:=actual_first_signed o width low g nz hd
  have bal:=congrFun first k
  change M b k=rearShift A g k*b k at bal
  rw [input,hk] at bal
  have dk:=second_recenter A b g k first
  rw [hk,input,z0] at dk
  change signedSecond A b k=2*(p*0+q*(t*b u))+headBeta g (2*t)*b k at dk
  have dz:=second_at_sink (b:=b) sink g (hd _) (sink_data o width low g nz hd sink).2
  have du : signedSecond A b u=B*b u:=second_at_neighbor o width low g nz hd sink sole
  have law:=congrFun (actual_signed_beta o width low g nz hd sink sole) k
  change g^2*(rearShift A g k*signedSecond A b k)=B*M (signedSecond A b) k at law
  rw [hk,input,dz,du,dk] at law
  change (q*b u)*(4*t*g^2-B*(2*g-t))=2*g^2*t*(3*t-2*g)*b k
  apply mul_left_cancel₀ hu
  dsimp only [B,headBeta] at law ⊢
  linear_combination law + g^2*(g^2+2*g*t-t^2)*bal

end RKResearch.Certified.Graded.RearRead
