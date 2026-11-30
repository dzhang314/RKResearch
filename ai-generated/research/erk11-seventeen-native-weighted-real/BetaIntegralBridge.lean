
module

public import BetaNativeModel
public import BetaReceiptDispatch

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh FinalQuadratic Polynomial Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 100000

private theorem accumRep {a : Ref} {b : ℝ} {ls : List Ref} {rs : List ℝ}
    (h : Represents a b) (r : RList ls rs) :
    Represents (accum arRef a ls) (accum arReal b rs) := by
  induction r generalizing a b with
  | nil=>exact h
  | cons hv _ ih=>exact ih (add_rep h hv)

private theorem zipRep (m : Nat) {ls : List Ref} {rs : List ℝ}
    (h : RList ls rs) (j : Nat) :
    RList ((ls.zipIdx j).map fun (a,k)=>arRef.mul a (moment arRef m k))
      ((rs.zipIdx j).map fun (a,k)=>arReal.mul a (moment arReal m k)) := by
  induction h generalizing j with
  | nil=>exact .nil
  | @cons a b as bs h _ ih=>
    simp only [List.zipIdx_cons,List.map_cons]
    refine .cons (mul_rep h ?_) (ih (j+1))
    simpa only [moment,arRef,arReal,Int.cast_natCast] using
      (literal_rep (fact j) (fact (j+m+1)))

theorem integralRep (m : Nat) {ls : List Ref} {rs : List ℝ}
    (h : RList ls rs) : Represents (integral arRef m ls) (integral arReal m rs) :=
  accumRep (literal_rep 0 1) (zipRep m h 0)

private theorem accum_sum (s : ℝ) (ls : List ℝ) : accum arReal s ls=s+ls.sum := by
  induction ls generalizing s with
  | nil=>simp [accum]
  | cons a ls ih=>
    change accum arReal (s+a) ls=s+(a+ls.sum)
    rw [ih,add_assoc]

private theorem integralCoeff (m j : Nat) (cs : List ℝ) :
    ((cs.zipIdx j).map (fun (a,k)=>arReal.mul a (moment arReal m k))).sum =
      ∑ k∈range cs.length,(pol cs).coeff k*Mpow m (j+k) := by
  induction cs generalizing j with
  | nil=>simp
  | cons a cs ih=>
      simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,List.length_cons]
      rw [ih (j+1)]
      let f (k : Nat) := (pol (a::cs)).coeff k*Mpow m (j+k)
      have hsum :
          (∑ k∈range (cs.length+1),f k)=(∑ k∈range cs.length,f (k+1))+f 0 :=
        Finset.sum_range_succ' f cs.length
      change a*moment arReal m j+
        (∑ k∈range cs.length,(pol cs).coeff k*Mpow m (j+1+k))=
        ∑ k∈range (cs.length+1),f k
      rw [hsum,momentReal]
      have he : f 0=a*Mpow m j := by
        simp only [f,pol,coeff_add,coeff_X_mul_zero,coeff_C_zero,add_zero]
      rw [he,add_comm (a*Mpow m j)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [f,pol,coeff_add,coeff_X_mul,coeff_C_succ,zero_add]
      rw [show j+1+k=j+(k+1) by omega]

theorem integralReal (m : Nat) (cs : List ℝ) :
    integral arReal m cs=betaPoly m cs.length (pol cs) := by
  rw [integral,accum_sum,show arReal.lit 0 1=0 by norm_num [arReal],
    zero_add,integralCoeff,beta_apply]
  simp

theorem leakageMass6 (m : Nat) (hm : m < 6) :
    v gmIds[m]! = betaPoly m 6 Gpoly := by
  have hp : integral arRef m (gIds.map some)=some gmIds[m]! :=
    of_decide_eq_true (List.all_eq_true.mp shiftedLeakageCode m (List.mem_range.mpr hm))
  have hr := integralRep m (dataRep gIds)
  have z := hr _ hp
  rw [z,integralReal]
  rfl

theorem leakageMass10 (m : Nat) (hm : m < 6) :
    v gmIds[m]! = betaPoly m 10 Gpoly := by
  rw [leakageMass6 m hm,betaCap _ 6 10 (by decide) Gpoly (by have := Leak.degree_G; omega)]

#print axioms integralReal
#print axioms leakageMass10
end ERKPhysical.BetaTables

