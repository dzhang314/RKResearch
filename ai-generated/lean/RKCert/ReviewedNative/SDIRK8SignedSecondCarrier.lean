module

public import RKCert.ReviewedNative.SDIRK8SignedTwoSiteRead
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K} {z u i : Fin s}

theorem TwoReceivers.clock (W : TwoReceivers A g z u i) (o : HasOrder 8 A b) (w : s≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀k,A k k=g) (term : Sink A z) (next : OnlyTo A z u) :
    rearShift A g i=2*rearShift A g u := by
  let M:=reverseStep A g
  let V:=reverseMark A g
  let f:=rearShift A g
  obtain ⟨hu,bu⟩:=neighbor_live o w lo g nz hd term next
  have atZ (v : Fin s→K) : V v z=0:=by
    change (1-g-nodes A z)*v z=0
    rw [(sink_data o w lo g nz hd term).2,sub_self,zero_mul]
  have rd (v : Fin s→K) (off : v z=0) : M v i=edgeMatrix A g u i*v u:=by
    change reverseStep A g v i=_
    rw [W.action next.1.symm,off,mul_zero,zero_add]
  have c:=congrFun (actual_signed_cubic o w lo g nz hd) i
  change 2*M (V (V b)) i-M (M (V b)) i-f i*M (V b) i=0 at c
  rw [rd _ (atZ _),rd _ (strict_at_sink term g (hd _) _),rd _ (atZ _)] at c
  have dead : M (V b) u=0:=by rw [strict_at_neighbor next g (hd _),atZ,mul_zero]
  rw [dead] at c
  change 2*(edgeMatrix A g u i*(f u*(f u*b u)))-edgeMatrix A g u i*0-f i*(edgeMatrix A g u i*(f u*b u))=0 at c
  change f i=2*f u
  have hs : f u≠0:=hu
  apply mul_right_cancel₀ (mul_ne_zero W.feed (mul_ne_zero hs bu))
  linear_combination -c

theorem TwoReceivers.residual (W : TwoReceivers A g z u i) (o : HasOrder 8 A b) (w : s≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀k,A k k=g) (term : Sink A z) (next : OnlyTo A z u) :
    let t:=rearShift A g u
    let v:=edgeMatrix A g u i*b u
    v*(4*t*g^2-headBeta g t*(2*g-t))=2*g^2*t*(3*t-2*g)*b i ∧
    edgeMatrix A g z i*b z+v=2*t*b i := by
  let t:=rearShift A g u
  let p:=edgeMatrix A g z i
  let q:=edgeMatrix A g u i
  let B:=headBeta g t
  let M:=reverseStep A g
  let V:=reverseMark A g
  have h0 : rearShift A g z=0:=by unfold rearShift;rw [(sink_data o w lo g nz hd term).2,sub_self]
  have z0 (v : Fin s→K) : V v z=0:=by change rearShift A g z*v z=0;rw [h0,zero_mul]
  have hu : t≠0:=(neighbor_live o w lo g nz hd term next).1
  have hi : rearShift A g i=2*t:=W.clock o w lo nz hd term next
  have input (v : Fin s→K) : M v i=p*v z+q*v u:=W.action next.1.symm v
  have first:=actual_first_signed o w lo g nz hd
  have bal:=congrFun first i
  change M b i=rearShift A g i*b i at bal
  rw [input,hi] at bal
  have di:=second_recenter A b g i first
  rw [hi,input,z0] at di
  change signedSecond A b i=2*(p*0+q*(t*b u))+headBeta g (2*t)*b i at di
  have dz:=second_at_sink (b:=b) term g (hd _) (sink_data o w lo g nz hd term).2
  have du : signedSecond A b u=B*b u:=second_at_neighbor o w lo g nz hd term next
  have law:=congrFun (actual_signed_beta o w lo g nz hd term next) i
  change g^2*(rearShift A g i*signedSecond A b i)=B*M (signedSecond A b) i at law
  rw [hi,input,dz,du,di] at law
  refine ⟨?_,bal⟩
  change (q*b u)*(4*t*g^2-B*(2*g-t))=2*g^2*t*(3*t-2*g)*b i
  apply mul_left_cancel₀ hu
  dsimp only [B,headBeta] at law ⊢
  linear_combination law+g^2*(g^2+2*g*t-t^2)*bal

end RKResearch.Certified.Graded.RearRead
