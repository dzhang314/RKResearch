module

public import RKCert.ReviewedNative.SDIRK8PhaseQuadraticNorm

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bilateral MidpointFour

inductive Guard where
  | gauss | half | donor | source | sink | next | cubic
  deriving DecidableEq

def gE : Expr:=.atom [0,1]
def sq (x : Expr) : Expr:=.times x x
def plus3 (x y z : Expr) : Expr:=.plus (.plus x y) z
def scaledQ (m : Model) (x : Expr) (b : ℤ) : Expr:=
  plus3 (.coeff m.n (sq x)) (.coeff b (.times (.atom m.a) x)) (.coeff (b*b) (.atom m.b))
def constE (m : Model) : Expr:=
  plus3 (.times (.atom m.a) (.atom m.b)) (.coeff (9*m.n) (.times gE (.atom m.b)))
    (.coeff (-6*m.n*m.n) (.atom [0,0,0,1]))
def linearE (m : Model) : Expr:=
  plus3 (.minus (sq (.atom m.a)) (.coeff m.n (.atom m.b))) (.coeff (9*m.n) (.times gE (.atom m.a)))
    (.coeff (18*m.n*m.n) (.atom [0,0,1]))

def guardE (m : Model) : Guard→Expr
  | .gauss => .atom [1,-20,90,-140,70]
  | .half => .atom [1,-2]
  | .donor => .atom [1,-6,7]
  | .source => scaledQ m gE 1
  | .sink => scaledQ m (.atom [1,-1]) 1
  | .next => scaledQ m (.atom [2,-1]) 3
  | .cubic => plus3 (.coeff m.n (sq (constE m)))
      (.coeff (-1) (.times (.atom m.a) (.times (constE m) (linearE m))))
      (.times (.atom m.b) (sq (linearE m)))

def Strong {K : Type*} [CommRing K] (m : Model) (g : K) : Prop:=
  ∀ t,Packing.read g (guardE m t)≠0

variable {K : Type*} [Field K] {g x : K} {m : Model}

theorem gauss_guard (a : Strong m g) : gauss (1-g)≠0 := by
  convert a .gauss using 1
  simp only [guardE,Packing.read,eval,gauss]
  push_cast
  ring

theorem half_guard (a : Strong m g) : 1-g≠g := by
  intro eq
  apply a .half
  simp only [guardE,Packing.read,eval]
  push_cast
  linear_combination eq

theorem donor_guard (a : Strong m g) : (1-2*g)^2-2*g*(1-2*g)-g^2≠0 := by
  convert a .donor using 1
  simp only [guardE,Packing.read,eval]
  push_cast
  ring

theorem cubic_guard (a : Strong m g) (rt : atQ m g x=0) : cubic g x≠0 := by
  intro ce
  have norm:=cubic_zero_norm g (m.n:K) (eval m.a g) (eval m.b g) x rt ce
  apply a .cubic
  simp only [guardE,plus3,linearE,constE,sq,gE,Packing.read,eval,mul_zero,add_zero]
  push_cast
  unfold scalarNorm c0 c1 at norm
  linear_combination norm

theorem site_guards (a : Strong m g) (rt : atQ m g x=0) : x≠g ∧ x≠1-g ∧ 3*x≠2-g := by
  change (m.n:K)*x^2+eval m.a g*x+eval m.b g=0 at rt
  constructor
  · rintro rfl
    apply a .source
    simp only [guardE,scaledQ,plus3,sq,gE,Packing.read,eval,mul_zero,add_zero]
    push_cast
    linear_combination rt
  constructor
  · intro hit
    apply a .sink
    rw [hit] at rt
    simp only [guardE,scaledQ,plus3,sq,Packing.read,eval,mul_zero,add_zero]
    push_cast
    linear_combination rt
  · intro hit
    apply a .next
    have h : 2-g=3*x:=hit.symm
    simp only [guardE,scaledQ,plus3,sq,Packing.read,eval,mul_zero,add_zero]
    push_cast
    linear_combination 9*rt+(m.n*(3*x+(2-g))+3*eval m.a g)*h

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
