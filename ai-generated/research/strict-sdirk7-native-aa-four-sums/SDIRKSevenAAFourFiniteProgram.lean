module

public import SDIRKSevenAAFourFiniteData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Program

variable {R : Type u} [Arithmetic R]

def qValues (s z : R) (i : Fin 4) : R := bihorner z s (qCoeffs i)

def bareValues (s z : R) (i : Fin 4) : R := bihorner z s (bareCoeffs i)

def wEdge (p q : Fin 4 → R) (i j : Fin 4) : R := p i*q j ⊖ p j*q i

def wDen (p q : Fin 4 → R) : R :=
  (wEdge p q 3 0+wEdge p q 2 1)*wEdge p q 3 2 ⊖
    wEdge p q 3 1*wEdge p q 3 1

def wNum (p q : Fin 4 → R) : R :=
  wEdge p q 3 1*wEdge p q 3 0 ⊖ wEdge p q 3 2*wEdge p q 2 0

def pDoubleH (u x : R) : R :=
  (numR 2*(u ⇈ 2)*(u ⊖ numR 1) ⊖
    numR 2*u*(u ⊖ numR 2)*(numR 2*u ⊖ numR 1)*x)+
    (u ⊖ numR 2)*((u ⊖ numR 1) ⇈ 2)*(x ⇈ 2)

def pLeg (j : Fin 2) (z x : R) : R :=
  if j=0 then numR 20*(x ⇈ 3) ⊖ numR 30*z*(x ⇈ 2)+numR 12*(z ⇈ 2)*x ⊖ (z ⇈ 3)
  else numR 70*(x ⇈ 4) ⊖ numR 140*z*(x ⇈ 3)+numR 90*(z ⇈ 2)*(x ⇈ 2) ⊖
    numR 20*(z ⇈ 3)*x+(z ⇈ 4)

def pClock (u : R) (i : Fin 3) : R := numR 1+numR i.val*u

def pDet (a b c : Fin 3 → R) : R :=
  a 0*(b 1*c 2 ⊖ b 2*c 1) ⊖ a 1*(b 0*c 2 ⊖ b 2*c 0)+a 2*(b 0*c 1 ⊖ b 1*c 0)

def pD (j : Fin 2) (z u v : R) : R :=
  pDet (fun i => pDoubleH u (pClock u i) ⇈ 2)
    (fun i => pDoubleH u (pClock u i)*pDoubleH v (z ⊖ pClock u i))
    (fun i => pLeg j z (pClock u i))

def pRaw (z u v : R) : R :=
  pD 0 z u v*pD 1 z v u+pD 1 z u v*pD 0 z v u

/-- Coordinate arithmetic of U²=sU-w. The raw projection uses no inverse
on pairs, so the unused total inverse is just the zero pair. -/
@[implicit_reducible]
def pairOps (s w : R) : Arithmetic (R×R) where
  intCast := fun n => ((n:R),numR 0)
  add := fun x y => (x.1+y.1,x.2+y.2)
  neg := fun x => (-x.1,-x.2)
  mul := fun x y => (x.1*y.1 ⊖ w*x.2*y.2,x.1*y.2+x.2*y.1+s*x.2*y.2)
  inv := fun _ => (numR 0,numR 0)

def pNorm (s z w : R) : R :=
  let D := @pRaw (R×R) (pairOps s w) (z,numR 0) (numR 0,numR 1) (s,-numR 1)
  (D.1 ⇈ 2)+s*D.1*D.2+w*(D.2 ⇈ 2)

def fourGates (s z : R) : R×R :=
  let p := qValues s z
  let q := bareValues s z
  let m := wDen p q
  (m,pNorm s z (wNum p q ⊘ m))

end Program

def vFour (i : Fin 4) : Value×Value :=
  let c := fourCfg i
  let e := fourData i
  let z := vMul c (vRoot c) (vInv c (iConst c e.lead))
  @fourGates Value (vOps c) (iConst c e.tag) z

def fourPassOne (i : Fin 4) : Bool :=
  let c := fourCfg i
  let d := vFour i
  (vInv c d.1).passed && (vInv c d.2).passed

def fourPassed : Bool := ([0,1,2,3] : List (Fin 4)).all fourPassOne

end RKResearch.Certified.MixedResidue.AAFour
end
