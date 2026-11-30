module

/-! Core-only rank-two scalar identities for the actual two-ended arithmetic chart. -/@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticAxisRank

universe w

theorem center_transfer {R : Type w} [Lean.Grind.CommRing R]
    (x a b t1 t2 r1 r2 f1 f2 : R)
    (ht : t1+2*x*t2=0) (hr : r1+2*x*r2=0)
    (h1 : f1=a*t1+b*r1) (h2 : f2=a*t2+b*r2) :
    f1+2*x*f2=0 := by
  calc
    f1+2*x*f2 = a*(t1+2*x*t2)+b*(r1+2*x*r2) := by rw [h1,h2]; grind
    _ = 0 := by grind

theorem rank_two_scale_quad {R : Type w} [Lean.Grind.CommRing R]
    (l j a b c d : R) (hc : c=l*a-j) (hd : d=l*b+j*l) :
    a*l^2+(b-c)*l-d=0 := by
  rw [hc,hd]
  grind

theorem rank_two_scale_quad_cleared {R : Type w} [Lean.Grind.CommRing R]
    (l j a b c d k N D : R)
    (hc : c=l*a-k*j) (hd : d=l*b+k*j*l) (hr : l*D=N) :
    a*N^2+(b-c)*N*D-d*D^2=0 := by
  rw [hc,hd,← hr]
  grind

end RKCert.Research.SDIRKEightArithmeticAxisRank

#print axioms RKCert.Research.SDIRKEightArithmeticAxisRank.center_transfer
#print axioms RKCert.Research.SDIRKEightArithmeticAxisRank.rank_two_scale_quad
#print axioms RKCert.Research.SDIRKEightArithmeticAxisRank.rank_two_scale_quad_cleared
