module

public import Init

/-! Scalar form of the rank-one rigidity test: a true signed three-node
rear cannot lose its next moment; a five-node front with four zero moments
has fourth moment equal to each cardinal numerator. Chronological fixed
rows and the paid order-eight mixed read are established in the packet. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8SilentEighthRigidity
variable {R : Type u} [Lean.Grind.CommRing R]

theorem threeNodeStep (a b c p q r : R)
    (h0 : p+q+r=0) (h1 : p*a+q*b+r*c=0) :
    p*a^2+q*b^2+r*c^2=p*(a-b)*(a-c) := by
  calc
    _ = p*(a-b)*(a-c)+(b+c)*(p*a+q*b+r*c)-b*c*(p+q+r) := by grind
    _ = _ := by rw [h0,h1]; grind

-- The equality is linear for every monic quartic, in particular the
-- cardinal quartic vanishing at the other four actual predecessor sites.
def evalQuartic (z3 z2 z1 z0 x : R) : R :=
  x^4 + z3*x^3 + z2*x^2 + z1*x + z0

private theorem stripZeros (a b c d e : R) : a+b*0+c*0+d*0+e*0=a := by grind

theorem fiveNodeStep (a b c d e ra rb rc rd re z3 z2 z1 z0 : R)
    (h0 : ra+rb+rc+rd+re=0)
    (h1 : ra*a+rb*b+rc*c+rd*d+re*e=0)
    (h2 : ra*a^2+rb*b^2+rc*c^2+rd*d^2+re*e^2=0)
    (h3 : ra*a^3+rb*b^3+rc*c^3+rd*d^3+re*e^3=0)
    (hb : evalQuartic z3 z2 z1 z0 b=0) (hc : evalQuartic z3 z2 z1 z0 c=0)
    (hd : evalQuartic z3 z2 z1 z0 d=0) (he : evalQuartic z3 z2 z1 z0 e=0) :
    ra*a^4+rb*b^4+rc*c^4+rd*d^4+re*e^4 = ra*evalQuartic z3 z2 z1 z0 a := by
  let m := ra*a^4+rb*b^4+rc*c^4+rd*d^4+re*e^4
  have H : ra*evalQuartic z3 z2 z1 z0 a + rb*evalQuartic z3 z2 z1 z0 b +
      rc*evalQuartic z3 z2 z1 z0 c + rd*evalQuartic z3 z2 z1 z0 d +
      re*evalQuartic z3 z2 z1 z0 e =
      m + z3*(ra*a^3+rb*b^3+rc*c^3+rd*d^3+re*e^3) +
      z2*(ra*a^2+rb*b^2+rc*c^2+rd*d^2+re*e^2) +
      z1*(ra*a+rb*b+rc*c+rd*d+re*e)+z0*(ra+rb+rc+rd+re) := by
    unfold evalQuartic m
    grind
  rw [h0,h1,h2,h3,hb,hc,hd,he] at H
  rw [stripZeros, stripZeros] at H
  exact H.symm

theorem cardinalQuartic (a b c d x : R) :
    evalQuartic (-(a+b+c+d)) (a*b+a*c+a*d+b*c+b*d+c*d)
      (-(a*b*c+a*b*d+a*c*d+b*c*d)) (a*b*c*d) x =
      (x-a)*(x-b)*(x-c)*(x-d) := by unfold evalQuartic; grind

theorem rankOneRigidity
    (noZero : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (rear front : R) (hr : rear≠0) (hf : front≠0)
    (mixed : rear*front=0) : False :=
  (noZero _ _ mixed).elim hr hf

#print axioms threeNodeStep
#print axioms fiveNodeStep
#print axioms cardinalQuartic
#print axioms rankOneRigidity
end RKCert.Portable.SDIRK8SilentEighthRigidity
