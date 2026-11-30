
module

public import CloneModePoolSmall

@[expose] public section

namespace ERKPhysical.HeadBasis
open ClockMesh NativeScalar FinalQuadratic ERKEndpoint ERKEndpoint.Reviewed
open RKResearch Cards Polynomial Finset ERK11CloneLagrange NativeOrdinary
open scoped Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 45000

private theorem no_doubled_site (r : Fin 2) (k : Fin (nOld r)) (e : k.val≠7) :
    atStage (activeAt k.val)≠12 ∧ atStage (activeAt k.val)≠13 := by
  have d : activeAt k.val < 17 := by
    have h := k.isLt
    unfold nOld at h
    unfold activeAt
    split <;> (try split) <;> omega
  have z (j : Fin 17) (hj : atStage (activeAt k.val)=j) : activeAt k.val=j.val := by
    have hh := congrArg (fun a:Fin 17=>a.val) hj
    change activeAt k.val % 17=j.val at hh
    rw [Nat.mod_eq_of_lt d] at hh
    exact hh
  constructor
  · intro h
    have a := z 12 h
    change activeAt k.val=12 at a
    unfold activeAt at a
    split at a <;> (try split at a) <;> omega
  · intro h
    have a := z 13 h
    have hk := k.isLt
    unfold nOld at hk
    change activeAt k.val=13 at a
    unfold activeAt at a
    split at a <;> (try split at a) <;> omega

private theorem hUOld : oldH (12:Fin 17)=Gpoly.eval (v 3)+v 6 := by
  change Gpoly.eval (clock 12)+v 6=_
  rw [c12]

private theorem hVOld : oldH (13:Fin 17)=Gpoly.eval (v 3)-v 6 := by
  change Gpoly.eval (clock 13)+ -(v 6)=_
  rw [c13,sub_eq_add_neg]

theorem rootedOwnPool (r : Fin 2) (k : Fin (nOld r)) (t : Tree) (ht:t.order ≤ 5)
    (m : ModeBefore (14+r.val)) :
    pool (fun i=>incoming A i (toRK t)) k.val=
      ((X^t.order+C (amplitude t)*Gpoly):ℝ[X]).eval (site r k) := by
  let f (i:Fin 17) := incoming A i (toRK t)
  let e := amplitude t
  have pe (x : ℝ) : ((X^t.order+C e*Gpoly):ℝ[X]).eval x=x^t.order+e*Gpoly.eval x := by
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C]
  change pool f k.val=((X^t.order+C e*Gpoly):ℝ[X]).eval (site r k)
  rw [pe,←clone_pool_clock r k]
  by_cases k7 : k.val=7
  · have hU : f 12=clock 12^t.order+e*oldH 12 := m t ht 12 (by decide) (by omega)
    have hV : f 13=clock 13^t.order+e*oldH 13 := m t ht 13 (by decide) (by omega)
    have e12 : clock 12=v 3 := c12
    have e13 : clock 13=v 3 := c13
    rw [k7,clone_pool_double,clone_pool_double,hU,hV,hUOld,hVOld,e12,e13]
    rw [show (v 3+v 3)/2=v 3 by ring]
    ring
  · have a := in_old_gate r k k7
    have noD := no_doubled_site r k k7
    let j := atStage (activeAt k.val)
    have h1 : f j=clock j^t.order+e*oldH j := m t ht j a.1 a.2
    have h2 : oldH j=Gpoly.eval (clock j) := by
      have z12 : j≠12 := noD.1
      have z13 : j≠13 := noD.2
      simp only [oldH,baseH,ite_eq_right z12,ite_eq_right z13,add_zero,clock]
    rw [clone_pool_regular f k.val k7,clone_pool_regular clock k.val k7,h1,h2]

#print axioms rootedOwnPool
end ERKPhysical.HeadBasis

