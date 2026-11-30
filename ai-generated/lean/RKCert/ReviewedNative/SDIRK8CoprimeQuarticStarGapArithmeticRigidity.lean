module

public import Init

/-! Commutative-ring scalar bridges for the five predecessor and three ordinary successor contrasts.
The tableau's moment membership, valuation bounds and finite polynomial families are in the source proof. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8CoprimeQuarticStarGapArithmeticRigidity
variable {R : Type u} [Lean.Grind.CommRing R]

private def cub (a b c d x : R) := a*x^3+b*x^2+c*x+d

theorem terminalAffine (a b x y : R)
    (hx : a+b*x = 0) (hy : a+b*y = 0) : b*(x-y)=0 := by
  calc b*(x-y) = (a+b*x)-(a+b*y) := by grind
       _ = 0 := by rw [hx,hy]; grind

theorem fifthResidue (a b c d r s t u v : R)
    (aa bb cc dd x ha hb hc hd hx : R)
    (h0 : r+s+t+u+v = 0)
    (h1 : r*aa+s*bb+t*cc+u*dd+v*x=0)
    (h2 : r*aa^2+s*bb^2+t*cc^2+u*dd^2+v*x^2=0)
    (h3 : r*aa^3+s*bb^3+t*cc^3+u*dd^3+v*x^3=0)
    (hr : r*ha+s*hb+t*hc+u*hd+v*hx=0)
    (p1 : ha=cub a b c d aa) (p2 : hb=cub a b c d bb)
    (p3 : hc=cub a b c d cc) (p4 : hd=cub a b c d dd) :
    v*(hx-cub a b c d x)=0 := by
  have h : r*cub a b c d aa+s*cub a b c d bb+t*cub a b c d cc+
      u*cub a b c d dd+v*cub a b c d x =
      a*(r*aa^3+s*bb^3+t*cc^3+u*dd^3+v*x^3)+
      b*(r*aa^2+s*bb^2+t*cc^2+u*dd^2+v*x^2)+
      c*(r*aa+s*bb+t*cc+u*dd+v*x)+d*(r+s+t+u+v) := by unfold cub; grind
  rw [h0,h1,h2,h3] at h
  rw [p1,p2,p3,p4] at hr
  calc v*(hx-cub a b c d x) =
      (r*cub a b c d aa+s*cub a b c d bb+t*cub a b c d cc+u*cub a b c d dd+v*hx)-
      (r*cub a b c d aa+s*cub a b c d bb+t*cub a b c d cc+u*cub a b c d dd+
       v*cub a b c d x) := by grind only
       _ = 0 := by rw [hr,h]; grind only

theorem threeOrdinaryTail (a b c p q r : R)
    (s0 : p+q+r=0) (s1 : p*a+q*b+r*c=0)
    (s2 : p*a^2+q*b^2+r*c^2=0) : p*(a-b)*(a-c)=0 := by
  calc p*(a-b)*(a-c) =
       (p*a^2+q*b^2+r*c^2)-(b+c)*(p*a+q*b+r*c)+b*c*(p+q+r) := by grind
       _ = 0 := by rw [s0,s1,s2]; grind

#print axioms terminalAffine
#print axioms fifthResidue
#print axioms threeOrdinaryTail
end RKCert.Portable.SDIRK8CoprimeQuarticStarGapArithmeticRigidity
