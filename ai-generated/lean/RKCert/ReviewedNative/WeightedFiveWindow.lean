module
public import RKCert.ReviewedNative.WindowPairing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.WeightedFiveWindow
open scoped BigOperators Matrix
open WindowPairing
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- A normalized table of linear-word moments. For an explicit
order-p method with p stages, p≥5, these are the first five
coordinates after weighting b by p! A^(p-5). No nonlinear trees
are used. Here d and n denote the next two backward rows. -/
structure Moments (P : R) (b d n c v : Fin 5 → R) : Prop where
  b1 : b ⬝ᵥ c = P*(P-1)*(P-2)
  b2 : b ⬝ᵥ (c*c) = 2*P*(P-1)
  b3 : b ⬝ᵥ (c*c*c) = 6*P
  b4 : b ⬝ᵥ (c*c*c*c) = 24
  bv : b ⬝ᵥ v = P*(P-1)
  bcv : b ⬝ᵥ (c*v) = 3*P
  bccv : b ⬝ᵥ (c*c*v) = 12
  d1 : d ⬝ᵥ c = P*(P-1)
  d2 : d ⬝ᵥ (c*c) = 2*P
  d3 : d ⬝ᵥ (c*c*c) = 6
  dv : d ⬝ᵥ v = P
  dcv : d ⬝ᵥ (c*v) = 3
  n1 : n ⬝ᵥ c = P
  n2 : n ⬝ᵥ (c*c) = 2
  nv : n ⬝ᵥ v = 1

/-- First cut: the four-site identity is a rank-one window
pairing. It holds here without any final-clock assumption. -/
theorem fourth_clock {P : R} {b d n c v : Fin 5→R}
    (h : Moments P b d n c v)
    (hc : c 0=0) (hv0 : v 0=0) (hv1 : v 1=0)
    (hd4 : d 4=0) (hn3 : n 3=0) (hn4 : n 4=0)
    (hP : IsUnit P) (hx : IsUnit (c 1)) : c 3=1 := by
  let x := c 1
  let z := c 3
  let L : Matrix (Fin 2) (Fin 5) R := Matrix.of (fun i k =>
    if i=0 then n k else d k*(c k-z))
  let V : Matrix (Fin 5) (Fin 2) R := Matrix.of (fun k j =>
    if j=0 then v k else (c k-x)*c k)
  have hs : ∀ i j l, l≠(2:Fin 5) → L i l*V l j=0 := by
    intro i j l hl
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp_all [L,V,x,z]
  have hdet := singleton_minor L V 2 hs 0 1 0 1
  have hn0 : (L*V) 0 0=1 := by
    simpa [L,V,Matrix.mul_apply,dotProduct] using h.nv
  have hn1 : (L*V) 0 1=2-P*x := by
    simp [L,V,Matrix.mul_apply,Fin.sum_univ_succ]
    have h1 := h.n1
    have h2 := h.n2
    simp [dotProduct,Fin.sum_univ_succ] at h1 h2
    linear_combination h2-x*h1
  have hd0 : (L*V) 1 0=3-P*z := by
    simp [L,V,Matrix.mul_apply,Fin.sum_univ_succ]
    have h1 := h.dv
    have h2 := h.dcv
    simp [dotProduct,Fin.sum_univ_succ] at h1 h2
    linear_combination h2-z*h1
  have hd1 : (L*V) 1 1=6-2*P*(x+z)+P*(P-1)*x*z := by
    simp [L,V,Matrix.mul_apply,Fin.sum_univ_succ]
    have h1 := h.d1
    have h2 := h.d2
    have h3 := h.d3
    simp [dotProduct,Fin.sum_univ_succ] at h1 h2 h3
    linear_combination h3-(x+z)*h2+x*z*h1
  rw [hn0,hn1,hd0,hd1] at hdet
  have hz : P*x*(z-1)=0 := by linear_combination -hdet
  have hu : IsUnit (P*x) := hP.mul hx
  apply hu.mul_left_cancel
  linear_combination hz

/-- The three tested columns span coordinates 2,3,4 whenever
their readings under the two rows and second-coordinate extraction
give a unit determinant. The proof needs no division. -/
theorem first_three_resolve {P : R} {b d n c v r : Fin 5→R}
    (h : Moments P b d n c v) (hc : c 0=0) (hv0 : v 0=0) (hv1 : v 1=0)
    (hd4 : d 4=0) (hP : IsUnit P) (hP3 : IsUnit (P-3)) (h2 : IsUnit (2:R))
    (hx : IsUnit (c 1)) (hr4 : r 4=0)
    (hrc : r ⬝ᵥ c=0) (hrcc : r ⬝ᵥ (c*c)=0) (hrv : r ⬝ᵥ v=0) :
    r 3=0 := by
  let L : Matrix (Fin 3) (Fin 3) R :=
    !![d 1,d 2,d 3;d 1*c 1,d 2*c 2,d 3*c 3;1,0,0]
  let V : Matrix (Fin 3) (Fin 3) R :=
    !![c 1,c 1*c 1,2*v 1-c 1*c 1;
       c 2,c 2*c 2,2*v 2-c 2*c 2;
       c 3,c 3*c 3,2*v 3-c 3*c 3]
  have hh1 := h.d1
  have hh2 := h.d2
  have hh3 := h.d3
  have hhv := h.dv
  have hhcv := h.dcv
  simp [dotProduct,Fin.sum_univ_succ,hc,hv0,hv1,hd4] at hh1 hh2 hh3 hhv hhcv
  have he : L*V=!![P*(P-1),2*P,0;2*P,6,0;c 1,c 1*c 1,-c 1*c 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L,V,Matrix.mul_apply,Fin.sum_univ_succ,hv1] <;>
      first | (ring;done) | (linear_combination hh1;done) |
        (linear_combination hh2;done) | (linear_combination hh3;done) |
        (linear_combination 2*hhv-hh2;done) |
        (linear_combination 2*hhcv-hh3;done)
  have hdet : (L*V).det=-(2*P*(P-3)*(c 1*c 1)) := by
    rw [he,Matrix.det_fin_three]
    simp
    ring
  have hu : IsUnit V.det := by
    have ha : IsUnit (-(2*P*(P-3)*(c 1*c 1))) :=
      (((h2.mul hP).mul hP3).mul (hx.mul hx)).neg
    rw [←hdet,Matrix.det_mul] at ha
    exact isUnit_of_mul_isUnit_right ha
  let S : Matrix (Fin 1) (Fin 3) R := !![r 1,r 2,r 3]
  have hzero : S*V=0 := by
    simp [dotProduct,Fin.sum_univ_succ,hc,hv0,hr4] at hrc hrcc hrv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S,V,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      first | (linear_combination hrc;done) | (linear_combination hrcc;done) |
        (linear_combination 2*hrv-hrcc;done)
  have hz : S=0 := by
    calc
      S = S*V*V⁻¹ := (Matrix.mul_nonsing_inv_cancel_right V S hu).symm
      _ = 0 := by rw [hzero,Matrix.zero_mul]
  exact congrArg (fun M : Matrix (Fin 1) (Fin 3) R => M 0 2) hz

/-- The same two chronological cuts prove the normalized five-site
obstruction. The earlier cut forces c4=1; the later one forces
the adjusted row to vanish there, despite its unit entry. -/
theorem impossible {P : R} {b d n c v : Fin 5→R}
    (h : Moments P b d n c v)
    (hc : c 0=0) (hv0 : v 0=0) (hv1 : v 1=0)
    (hd4 : d 4=0) (hn3 : n 3=0) (hn4 : n 4=0)
    (hP : IsUnit P) (hP3 : IsUnit (P-3)) (hP4 : IsUnit (P-4)) (h2 : IsUnit (2:R))
    (hx : IsUnit (c 1)) (hd3 : IsUnit (d 3)) : False := by
  have hclock := fourth_clock h hc hv0 hv1 hd4 hn3 hn4 hP hx
  let r : Fin 5→R := fun i => (P-4)*d i-b i*(1-c i)
  have hrc : r ⬝ᵥ c=0 := by
    have h1 := h.b1; have h2 := h.b2; have h3 := h.d1
    simp [dotProduct,Fin.sum_univ_succ,r] at h1 h2 h3 ⊢
    linear_combination (P-4)*h3-h1+h2
  have hrcc : r ⬝ᵥ (c*c)=0 := by
    have h1 := h.b2; have h2 := h.b3; have h3 := h.d2
    simp [dotProduct,Fin.sum_univ_succ,r] at h1 h2 h3 ⊢
    linear_combination (P-4)*h3-h1+h2
  have hrv : r ⬝ᵥ v=0 := by
    have h1 := h.bv; have h2 := h.bcv; have h3 := h.dv
    simp [dotProduct,Fin.sum_univ_succ,r] at h1 h2 h3 ⊢
    linear_combination (P-4)*h3-h1+h2
  have hrccc : r ⬝ᵥ (c*c*c)=0 := by
    have h1 := h.b3; have h2 := h.b4; have h3 := h.d3
    simp [dotProduct,Fin.sum_univ_succ,r] at h1 h2 h3 ⊢
    linear_combination (P-4)*h3-h1+h2
  have hrcv : r ⬝ᵥ (c*v)=0 := by
    have h1 := h.bcv; have h2 := h.bccv; have h3 := h.dcv
    simp [dotProduct,Fin.sum_univ_succ,r] at h1 h2 h3 ⊢
    linear_combination (P-4)*h3-h1+h2
  let s : Fin 5→R := fun i=>r i*(c i-c 4)
  have hs4 : s 4=0 := by simp [s]
  have hsc : s ⬝ᵥ c=0 := by
    simp [dotProduct,Fin.sum_univ_succ,s] at hrc hrcc ⊢
    linear_combination hrcc-c 4*hrc
  have hscc : s ⬝ᵥ (c*c)=0 := by
    simp [dotProduct,Fin.sum_univ_succ,s] at hrcc hrccc ⊢
    linear_combination hrccc-c 4*hrcc
  have hsv : s ⬝ᵥ v=0 := by
    simp [dotProduct,Fin.sum_univ_succ,s] at hrv hrcv ⊢
    linear_combination hrcv-c 4*hrv
  have hs3 := first_three_resolve h hc hv0 hv1 hd4 hP hP3 h2 hx hs4 hsc hscc hsv
  have hr3 : r 3=(P-4)*d 3 := by simp [r,hclock]
  have hu : IsUnit (r 3) := by rw [hr3]; exact hP4.mul hd3
  have one_sub : 1-c 4=0 := by
    apply hu.mul_left_cancel
    simpa [s,hclock] using hs3
  have hr4 : r 4=0 := by simp [r,hd4,one_sub]
  have hr30 := first_three_resolve h hc hv0 hv1 hd4 hP hP3 h2 hx hr4 hrc hrcc hrv
  rw [hr30] at hu
  exact not_isUnit_zero hu

end RKResearch.Certified.WeightedFiveWindow
