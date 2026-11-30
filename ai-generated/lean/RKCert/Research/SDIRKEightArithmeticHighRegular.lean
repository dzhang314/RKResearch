module

/-! Core-only same-orientation graph and trace gates after the genuine affine h line. -/@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticHighRegular

universe w

theorem trace_homogeneous {R : Type w} [Lean.Grind.CommRing R]
    (l J K N D a c F T M : R)
    (hgraph : D*l=N) (hread : D*K*J=N*a-D*c)
    (htrace : l*F-J*T+M=0) :
    K*(N*F+D*M)-(N*a-D*c)*T=0 := by
  rw [← hread,← hgraph]
  calc
    K*(D*l*F+D*M)-(D*K*J)*T = D*K*(l*F-J*T+M) := by grind
    _ = 0 := by grind

theorem sign_norm_clear {R : Type w} [Lean.Grind.CommRing R]
    (E O d D : R) (h : E+d*O=0) (hd : d^2=D) :
    E^2-D*O^2=0 := by
  have e : E= -d*O := by grind
  rw [e,← hd]
  grind

theorem same_sign_mixed_clear {R : Type w} [Lean.Grind.CommRing R]
    (E O F P d D : R) (hE : E+d*O=0) (hF : F+d*P=0) (hd : d^2=D) :
    E*P-F*O=0 ∧ E*F-D*O*P=0 := by
  have he : E= -d*O := by grind
  have hf : F= -d*P := by grind
  rw [he,hf,← hd]
  constructor <;> grind

theorem pseudo_pair_step {R : Type w} [Lean.Grind.CommRing R]
    (E O d U l a b : R) (h : E+d*O=0) (hU : U=0) :
    (l*E-a*U)+d*(l*O-b*U)=0 := by
  calc
    (l*E-a*U)+d*(l*O-b*U) = l*(E+d*O)-(a+d*b)*U := by grind
    _ = 0 := by grind

end RKCert.Research.SDIRKEightArithmeticHighRegular

#print axioms RKCert.Research.SDIRKEightArithmeticHighRegular.trace_homogeneous
#print axioms RKCert.Research.SDIRKEightArithmeticHighRegular.sign_norm_clear
#print axioms RKCert.Research.SDIRKEightArithmeticHighRegular.same_sign_mixed_clear
#print axioms RKCert.Research.SDIRKEightArithmeticHighRegular.pseudo_pair_step
