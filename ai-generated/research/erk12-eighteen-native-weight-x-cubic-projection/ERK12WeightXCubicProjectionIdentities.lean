module
public import ERK12WeightXCubicScalarData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic


noncomputable section

variable {R : Type*} [CommRing R]

theorem weight_x_d1 (x u : R) : d1 x u=e1 x u+36*x*e0 x u := by
  simp only [d1,d1C0,d1C1,d1C2,e1,e1C0,e1C1,e1C2,e1C3,e0,e0C0,e0C1,e0C2,e0C3]
  ring

theorem weight_x_d2 (x u : R) : d2 x u=e2 x u-9*x^2*e0 x u := by
  simp only [d2,d2C0,d2C1,d2C2,e2,e2C0,e2C1,e2C2,e2C3,e0,e0C0,e0C1,e0C2,e0C3]
  ring

theorem weight_x_linear (x u : R) : 3*d2 x u+2*x*d1 x u=ell x*u-N x := by
  simp only [d2,d2C0,d2C1,d2C2,d1,d1C0,d1C1,d1C2,ell,N,j5]
  ring

theorem weight_x_clear_F (x : R) :
    e0C0 x*(ell x)^3+e0C1 x*N x*(ell x)^2+e0C2 x*(N x)^2*ell x+e0C3 x*(N x)^3
      =77*j5 x*F30 x := by
  simp only [e0C0,e0C1,e0C2,e0C3,N,ell,j5,F30]
  ring

theorem weight_x_clear_G (x : R) :
    d1C0 x*(ell x)^2+d1C1 x*N x*ell x+d1C2 x*(N x)^2
      =693*x^2*j5 x*G20 x := by
  simp only [d1C0,d1C1,d1C2,N,ell,j5,G20]
  ring

/-- Division-free identities first; only the two actual nonzero
guard factors are canceled. No leading coefficient is assumed by fiat. -/
theorem weight_x_project_of_zero_rows {K : Type*} [Field K] [CharZero K] {x u : K}
    (xNe : x≠0) (jNe : j5 x≠0) (h0 : e0 x u=0) (h1 : e1 x u=0) (h2 : e2 x u=0) :
    F30 x=0 ∧ G20 x=0 := by
  have hd1 : d1 x u=0 := by rw [weight_x_d1,h1,h0,mul_zero,add_zero]
  have hd2 : d2 x u=0 := by rw [weight_x_d2,h2,h0,mul_zero,sub_zero]
  have solve := weight_x_linear x u
  rw [hd1,hd2,mul_zero,mul_zero,add_zero] at solve
  have s : ell x*u=N x := sub_eq_zero.mp solve.symm
  have F := weight_x_clear_F x
  rw [←s] at F
  have ee : e0C0 x*(ell x)^3+e0C1 x*(ell x*u)*(ell x)^2+
      e0C2 x*(ell x*u)^2*ell x+e0C3 x*(ell x*u)^3=(ell x)^3*e0 x u := by
    simp only [e0]
    ring
  rw [ee,h0,mul_zero] at F
  have G := weight_x_clear_G x
  rw [←s] at G
  have de : d1C0 x*(ell x)^2+d1C1 x*(ell x*u)*ell x+
      d1C2 x*(ell x*u)^2=(ell x)^2*d1 x u := by
    simp only [d1]
    ring
  rw [de,hd1,mul_zero] at G
  refine ⟨(mul_eq_zero.mp F.symm).resolve_left (mul_ne_zero (by norm_num) jNe),?_⟩
  exact (mul_eq_zero.mp G.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 xNe)) jNe)

#print axioms weight_x_project_of_zero_rows

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
