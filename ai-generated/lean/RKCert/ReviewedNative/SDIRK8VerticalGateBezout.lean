module

public import RKCert.ReviewedNative.SDIRK8NineSimultaneousVerticalReads
public import RKCert.ReviewedNative.IntegerPackedExprEquality
import Mathlib.Tactic.Ring

@[expose] public section

/-! An integer polynomial identity in the original two-site entries is a
sufficient obstruction whenever its only surviving factor is a power of
the strict diagonal. No central read or polynomial leading term is divided out. -/
namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def detExpr (t : Two ZP) : Expr := .minus
  (.times (.atom (t false false)) (.atom (t true true)))
  (.times (.atom (t false true)) (.atom (t true false)))

def mixedExpr (b t : Two ZP) : Expr := .minus (.minus (.plus
  (.times (.atom (b false false)) (.atom (t true true)))
  (.times (.atom (t false false)) (.atom (b true true))))
  (.times (.atom (b false true)) (.atom (t true false))))
  (.times (.atom (t false true)) (.atom (b true false)))

def combinationExpr (p q : ZP) (b t : Two ZP) : Expr :=
  .plus (.times (.atom p) (detExpr t)) (.times (.atom q) (mixedExpr b t))

private theorem det_scale {K : Type*} [CommRing K] (s : K) (a : Two K) :
    detTwo (fun i j=>s*a i j)=s^2*detTwo a := by
  unfold detTwo
  ring

private theorem mixed_scale {K : Type*} [CommRing K] (s : K) (a b : Two K) :
    polar (fun i j=>s*a i j) (fun i j=>s*b i j)=s^2*polar a b := by
  unfold polar
  ring

theorem coprime_exit {K : Type*} [Field K] [CharZero K] (g t u : K) (ng : g≠0)
    (h : adaptedGates g t u) (m n : Two ZP) (p q : ZP) (L : ℤ) (k B : ℕ) (nL : L≠0)
    (left : ∀i j,40320*cells g t u [] i j=eval (m i j) g)
    (right : ∀i j,40320*cells g t u [.hop g] i j=eval (n i j) g)
    (certificate : equalCheck B (combinationExpr p q m n) (.atom (shift [L] k))=true) : False := by
  have mass : (fun i j=>eval (m i j) g)=(fun i j=>40320*cells g t u [] i j) :=
    funext (fun i=>funext (fun j=>(left i j).symm))
  have hop : (fun i j=>eval (n i j) g)=(fun i j=>40320*cells g t u [.hop g] i j) :=
    funext (fun i=>funext (fun j=>(right i j).symm))
  have s : detTwo (fun i j=>eval (n i j) g)=0 := by
    rw [hop,det_scale,h.strict,mul_zero]
  have a : polar (fun i j=>eval (m i j) g) (fun i j=>eval (n i j) g)=0 := by
    rw [mass,hop,mixed_scale,h.mixedMass,mul_zero]
  have e:=eq_of_packed g certificate
  change eval p g*detTwo (fun i j=>eval (n i j) g)+
    eval q g*polar (fun i j=>eval (m i j) g) (fun i j=>eval (n i j) g)=eval (shift [L] k) g at e
  rw [s,a,mul_zero,mul_zero,add_zero,eval_shift,show eval [L] g=(L:K) by simp [eval]] at e
  exact (mul_ne_zero (pow_ne_zero _ ng) (Int.cast_ne_zero.mpr nL)) e.symm

end RKResearch.Certified.Graded.DepthNine.VerticalNodes
