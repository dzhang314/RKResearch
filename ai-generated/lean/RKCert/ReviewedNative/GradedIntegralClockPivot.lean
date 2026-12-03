module

public import RKCert.ReviewedNative.GradedIntegralMovingCubic
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing Circuit

/-- The second and third Bézout rows kill (1,x,x²). The resulting linear
equation is valid even if either cubic loses degree or the pivot vanishes. -/
theorem last_two_rows {R : Type*} [CommRing R] (p q : Cubic R) (x : R)
    (f : p.eval x=0) (h : q.eval x=0) :
    let m:=bezout p q
    (m.b*m.f-m.c*m.e)+(m.d*m.f-m.e*m.e)*x=0 := by
  let m:=bezout p q
  have r : m.b+m.d*x+m.e*x^2=0:=by
    change (bezout p q).b+(bezout p q).d*x+(bezout p q).e*x^2=0
    unfold bezout
    unfold Cubic.eval at f h
    linear_combination (p.c+x*p.d)*h-(q.c+x*q.d)*f
  have s : m.c+m.e*x+m.f*x^2=0:=by
    change (bezout p q).c+(bezout p q).e*x+(bezout p q).f*x^2=0
    unfold bezout
    unfold Cubic.eval at f h
    linear_combination p.d*h-q.d*f
  change (m.b*m.f-m.c*m.e)+(m.d*m.f-m.e*m.e)*x=0
  linear_combination m.f*r-m.e*s

def pivot (p q : Cubic Expr) : Pair Expr :=
  let b:=cr p.c q.a q.c p.a
  let c:=cr p.d q.a q.d p.a
  let d:=Expr.plus c (cr p.c q.b q.c p.b)
  let e:=cr p.d q.b q.d p.b
  let f:=cr p.d q.c q.d p.c
  ⟨cr b f c e,cr d f e e⟩

theorem pivot_zero {R : Type*} [CommRing R] (g x : R) (p q : Cubic Expr)
    (f : (onCubic (Packing.read g) p).eval x=0) (h : (onCubic (Packing.read g) q).eval x=0) :
    Packing.read g (pivot p q).x+Packing.read g (pivot p q).z*x=0 := by
  have eq:=last_two_rows (onCubic (Packing.read g) p) (onCubic (Packing.read g) q) x f h
  simpa only [pivot,cr,Packing.read,bezout,onCubic,add_sub_assoc] using eq

/-- Reconstruct a homogeneous linear coordinate only after a separate
nonzero integer unit has certified that its coefficient cannot vanish. -/
theorem solve_pivot {K : Type*} [Field K] [CharZero K] (g x : K) (v : Pair Expr)
    (D J : ℤ) (n inv : ZP) (nj : J≠0)
    (eq : Packing.read g v.x+Packing.read g v.z*x=0)
    (candidate : Packing.read g (.plus (.coeff D v.x) (.times v.z (.atom n)))=0)
    (unit : Packing.read g (.minus (.times v.z (.atom inv)) (.atom [J]))=0) :
    (D:K)*x=eval n g := by
  have h : Packing.read g v.z * eval inv g=(J:K):=by
    apply sub_eq_zero.mp
    simpa only [Packing.read,eval,mul_zero,add_zero] using unit
  have nz : Packing.read g v.z≠0:=fun z=> (show (J:K)≠0 by exact_mod_cast nj)
    (by rw [←h,z,zero_mul])
  apply mul_left_cancel₀ nz
  change (D:K)*Packing.read g v.x+Packing.read g v.z*eval n g=0 at candidate
  linear_combination (D:K)*eq-candidate

def nextPivot (f : Bi ZP) (n : ZP) (D : ℤ) : Pair Expr :=
  ⟨.plus (.times (.atom f.xz) (.atom n)) (.coeff D (.atom f.zz)),
   .plus (.times (.atom f.xx) (.atom n)) (.coeff D (.atom f.zx))⟩

theorem nextPivot_zero {K : Type*} [Field K] (g x y : K) (f : Bi ZP) (n : ZP) (D : ℤ)
    (px : (D:K)*x=eval n g) (paid : (onBi (fun p=>eval p g) f).eval ⟨x,1⟩ ⟨y,1⟩=0) :
    Packing.read g (nextPivot f n D).x+Packing.read g (nextPivot f n D).z*y=0 := by
  simp only [nextPivot,Packing.read,←px]
  unfold onBi Bi.eval at paid
  linear_combination (D:K)*paid

end RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
