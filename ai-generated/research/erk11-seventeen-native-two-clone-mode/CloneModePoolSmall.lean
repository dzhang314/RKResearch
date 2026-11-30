
module

public import CloneModePreamble

@[expose] public section
namespace ERKPhysical.HeadBasis
open ClockMesh NativeScalar FinalQuadratic ERKEndpoint ERKEndpoint.Reviewed
open RKResearch Cards Polynomial Finset ERK11CloneLagrange NativeOrdinary
open scoped Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 35000

theorem clone_pool_clock (r : Fin 2) (k : Fin (nOld r)) :
    pool clock k.val=site r k :=
  oldSitesClock r (fun _=>nativeX) k

theorem clone_pool_regular (f : Fin 17→ℝ) (k : Nat) (hk:k≠7) :
    pool f k=f (atStage (activeAt k)) := by
  simp only [pool,poolNat,hk,ite_false]

theorem clone_pool_double (f : Fin 17→ℝ) :
    pool f 7=(f 12+f 13)/2 := rfl

theorem clone_pool_honest (r : Fin 2) (k : Fin (nOld r))
    (f : Fin 17→ℝ) (P : ℝ[X])
    (paid : ∀ j:Fin 17,eligible j→j.val < 14+r.val→f j=P.eval (clock j)) :
    pool f k.val=P.eval (site r k) := by
  rw [←clone_pool_clock r k]
  by_cases k7 : k.val=7
  · have hU : f 12=P.eval (clock 12) := paid 12 (by decide) (by omega)
    have hV : f 13=P.eval (clock 13) := paid 13 (by decide) (by omega)
    have e12 : clock 12=v 3 := c12
    have e13 : clock 13=v 3 := c13
    rw [k7,clone_pool_double,clone_pool_double,hU,hV,e12,e13]
    rw [show (v 3+v 3)/2=v 3 by ring]
    ring
  · have reads := in_old_gate r k k7
    rw [clone_pool_regular f k.val k7,clone_pool_regular clock k.val k7]
    exact paid _ reads.1 reads.2

theorem pSmallForPool (r : Fin 2) (k : Fin (nOld r)) (t : Tree) (ht:t.order ≤ 5)
    (m : ModeBefore (14+r.val)) :
    pool (allProfile t) k.val=(site r k)^(t.order-1) := by
  have h := clone_pool_honest r k (allProfile t) ((X:ℝ[X])^(t.order-1))
    (fun j hj hlt=>by rw [native_small_profiles _ m t ht j hj hlt,eval_pow,eval_X])
  simpa only [eval_pow,eval_X] using h

end ERKPhysical.HeadBasis

