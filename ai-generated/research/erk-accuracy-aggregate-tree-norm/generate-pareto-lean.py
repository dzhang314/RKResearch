"""Generate small literal rational frontier certificates (budget 4)."""
from pareto_probe import *
from collections import Counter
from math import factorial,prod

def gamma(t):return (1+sum(size(u) for u in t))*prod(gamma(u) for u in t)
def size(t):return 1+sum(size(u) for u in t)
def sigma(t):return prod(sigma(u) for u in t)*prod(factorial(v) for v in Counter(t).values())
def tree(t):
    a="FiniteRootedTree.leaf"
    for u in t:a=f"(FiniteRootedTree.butcherProduct {a} {tree(u)})"
    return a
def rat(x):
    x=Q(x);return str(x.numerator) if x.denominator==1 else f"({x.numerator}/{x.denominator})"
def vec(xs,f=rat):return "!["+", ".join(map(f,xs))+"]"
def main():
    data=json.loads(Path(__file__).with_name("pareto-output.json").read_text())
    ts=direct_shapes(5);us=[t for n in range(1,5) for t in direct_shapes(n)]
    pre="""module
public import RKCert.ReviewedNative.FixedStageLeastSquares
public import RKCert.ReviewedNative.FiniteOrderCheck
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
namespace RKResearch.Certified.ParetoBudgetFour
open RKResearch
open RKResearch.Certified.FixedStageLeastSquares
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
    p=Path(__file__).resolve().parents[2]/"lean/RKCert/ReviewedNative/ParetoBudgetFour.lean"
    A=[row+[0]*(13-len(row)) for row in problem(False)[0]]
    pre+=f"def A : Matrix (Fin 13) (Fin 13) ℚ := !!["+";\n  ".join(", ".join(map(rat,row)) for row in A)+"]\n"
    pre+=f"def ts : Fin 9 → FiniteRootedTree := {vec(ts,tree)}\n"
    pre+=f"def us : Fin 8 → FiniteRootedTree := {vec(us,tree)}\n"
    pre+="theorem grades : ∀ j, (us j).order ≤ 4 := by decide +kernel\n"
    for name,scaled in (("relative",False),("conventional",True)):
        A,b0,N,G,best=problem(scaled);B=augmented(A)
        x,lam=budget_output(data[name],4)
        c=next(c for c in data[name]["regions"] if S.Rational(c["lo"])<=lam and (c["hi"] is None or lam<=S.Rational(c["hi"])))
        dual=iter(S.Matrix(list(map(S.Rational,c["dual_intercept"])))+lam*S.Matrix(list(map(S.Rational,c["dual_slope"]))))
        d=S.Matrix([best*(lam*sg if sg else next(dual)) for sg in c["sign"]]);l=best*lam
        W=matrix(np.array([tree_features(B,t,scaled)[0] for t in ts],dtype=object));r=W[:,13];W=W[:,:13]
        V=matrix(np.array([tree_features(B,t,False)[0][:-1] for t in us],dtype=object))
        grad=W.T*(W*x-r)+d;m=choose_solution(V.T,grad)
        assert V.T*m==grad and all(-l<=di<=l and di*xi==l*abs(xi) for di,xi in zip(d,x))
        assert sum(map(abs,x))==4
        w=[Q(1,sigma(t)) if scaled else Q(gamma(t)) for t in ts]
        assert all(r[i]==(Q(1,gamma(t)*sigma(t)) if scaled else 1) for i,t in enumerate(ts))
        pre+=f"\nnamespace {name}\n"
        for key,xs,n in (("x",x,13),("d",d,13),("m",m,8),("w",w,9),("r",r,9)):
            pre+=f"def {key} : Fin {n} → ℚ := {vec(xs)}\n"
        pre+=f"def l : ℚ := {rat(l)}\n"
        pre+="""
theorem order : HasOrder 4 A x := (checkOrder_iff A x 4).mp (by decide +kernel)
theorem penalty : 0 ≤ l := by decide +kernel
theorem bounds : ∀ i, -l ≤ d i ∧ d i ≤ l := by decide +kernel
theorem support : ∀ i, d i*x i=l*|x i| := by decide +kernel
theorem budget : ∑ i, |x i| = 4 := by decide +kernel
theorem rows : ∀ i,
    (∑ t, (treeWeightMap A ts w x t-r t)*(w t*Φ (ts t) A i))+d i =
      ∑ j, m j*(((us j).factorial : ℚ)*Φ (us j) A i) := by decide +kernel

/-- Global fixed-stage budget-four optimum over any ordered field. -/
theorem optimal {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (y : Fin 13 → F) (hy : HasOrder 4 (A.map (Rat.castHom F)) y)
    (hb : ∑ i, |y i| ≤ 4) :
    (∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) (fun i => (x i : F)) t-(r t : F))^2) ≤
    ∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) y t-(r t : F))^2 := by
  apply rat_rk_budget_optimal A ts us w r 4 grades x d m l order penalty bounds support rows y hy
  have h : ∑ i, |(x i : F)| = 4 := by
    have h := congrArg (Rat.castHom F) budget
    rw [map_sum] at h
    change (∑ i, ((|x i| : ℚ) : F)) = ((4 : ℚ) : F) at h
    simpa only [Rat.cast_abs, Rat.cast_ofNat] using h
  rw [h]
  exact hb

"""
        pre+=f"end {name}\n"
    p.write_text(pre+"\nend RKResearch.Certified.ParetoBudgetFour\n")
if __name__=="__main__":main()
