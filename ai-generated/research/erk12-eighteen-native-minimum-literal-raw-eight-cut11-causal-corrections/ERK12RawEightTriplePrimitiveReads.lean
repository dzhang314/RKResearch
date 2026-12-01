module
public import ERK12RawEightTripleRealTransfer
public import ERK12QZeroPrimitiveCalibration
public import ERK12NativeCardinalDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare CardinalPair Polynomial
noncomputable section

/-- The division-free formal real tape matches exactly the
native, derivative-free cardinal input integration. -/
theorem triple_cPrim_actual (g x : ℝ) :
    cPrim realOps g x=420*(primitive (cardinalInput g)).eval x := by
  simp only [cPrim,cardinalInput,map_add,primitive_monomial,eval_add,eval_monomial,
    cardinalQ3,cardinalQ2,cardinalQ1,cardinalQ0,Nat.cast_ofNat,Nat.reduceAdd,
    j420,power,QZeroSquare.sum,List.foldr_cons,List.foldr_nil,sub,realOps]
  norm_num
  <;> ring

#print axioms triple_cPrim_actual

end
end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
