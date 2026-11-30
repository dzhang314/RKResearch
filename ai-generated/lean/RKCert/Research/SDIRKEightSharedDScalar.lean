module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.Basic

/-! Scalar paid gates at the common doubled endpoint. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightSharedDScalar

theorem shared_endpoint_product {R : Type*} [CommRing R] [IsDomain R]
    (l a b lam x y : R) (h₀ : l=x*(a+b*x)) (h₁ : l=y*(a+b*y))
    (hxy : x≠y) (hx : 2*x=1) (hy : y=lam*x) : b*lam=-(4*l) := by
  have hd : (x-y)*(a+b*(x+y))=0 := by linear_combination h₁-h₀
  have ha := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hxy)
  have hp : b*x*y=-l := by linear_combination x*ha+h₀
  calc
    b*lam = (b*lam)*(2*x)^2 := by rw [hx]; simp
    _ = 4*(b*x*(lam*x)) := by ring1
    _ = -(4*l) := by rw [← hy,hp]; ring1

theorem shared_scaled_head_read {R : Type*} [CommRing R]
    (lam l b j a abar g : R) (h : l=g*(a+b*g))
    (hJ : j=b*lam) (hbar : abar=lam*a) :
    g*abar=lam*l-j*g^2 := by
  rw [hJ,hbar]
  linear_combination -lam*h

theorem shared_scaled_origin_read {R : Type*} [CommRing R]
    (lam l b j a abar g : R) (h : l=g*(a+b*g)) (hg : 2*g=1)
    (hJ : j=b*lam) (hj : j=-(4*l)) (hbar : abar=lam*a) :
    2*abar=-(j*(1+lam)) := by
  have hfold : 4*l=2*a+b := by
    calc
      4*l = 2*(2*g)*a+b*(2*g)^2 := by rw [h]; ring1
      _ = 2*a+b := by rw [hg]; ring1
  rw [hbar]
  linear_combination -lam*hfold+hJ+lam*hj

theorem shared_graph_scale_unique {R : Type*} [CommRing R] [IsDomain R]
    (n g m lam μ : R) (hn : n≠0) (hlam : g*m=lam*n) (hμ : g*m=μ*n) : lam=μ := by
  have h : (lam-μ)*n=0 := by linear_combination hμ-hlam
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)

end RKCert.Research.SDIRKEightSharedDScalar
