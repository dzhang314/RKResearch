module

public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-! Four literal coefficients of the characteristic-zero quadratic
face pilot. No dependency on the actual tensor or a power-series ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

variable {K : Type*} [Field K]

/-- Stock (not historical primitive) cubic face fixture from the
exact pilot. Coefficients are in increasing face-ordinate order. -/
noncomputable def quadraticClockFaceLiteral (z : K) : K[X] :=
  C (-(0x5582c3541:K)-(0x21a143e8ad/2)*z+0x8a36e856*z^2+(0x365b637af/2)*z^3)+
  C ((0x13e7f20d5/2)+(0x3ea12008d/2)*z-0x1017de72*z^2-(0x6539d573/2)*z^3)*X+
  C (-(0x62cdae3:K)-(0x26d96d05/2)*z+0xa2bd36*z^2+(0x3eac267/2)*z^3)*X^2+
  C ((0x149eb6:K)+(0x804efd/2)*z-0x41fbe*z^2-(0xbaa17/2)*z^3)*X^3

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
