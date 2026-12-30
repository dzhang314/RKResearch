module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.PaidStageOrderThree
open scoped BigOperators
variable {R : Type*} [CommRing R] {s : ℕ}

def read (b v : Fin s→R) : R := ∑ i,b i*v i

/-- Matrix-vector multiplication in stage coordinates. -/
def mv (A : Fin s→Fin s→R) (v : Fin s→R) : Fin s→R :=
  fun i=>∑ j,A i j*v j

/-- The usual D(1) row identity gives the integration-by-parts
relation on every stage vector. -/
theorem row_relation (A : Fin s→Fin s→R) (b c : Fin s→R)
    (h : ∀ j,(∑ i,b i*A i j)=b j*(1-c j)) (v : Fin s→R) :
    read b (mv A v)+read b (c*v)=read b v := by
  have he : read b (mv A v)=∑ j,b j*(1-c j)*v j := by
    unfold read mv
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [←h,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  unfold read
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ring

/-- A stage-order defect confined to zero-output stages is annihilated
even after arbitrary coordinatewise multiplication. -/
theorem weighted_mul (b v w : Fin s→R) (k : R)
    (h : ∀ i,b i*(k*v i-w i)=0) (f : Fin s→R) :
    k*read b (f*v)=read b (f*w) := by
  unfold read
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  linear_combination f i * h i

theorem weighted_square (b v c : Fin s→R)
    (h : ∀ i,b i*(2*v i-c i^2)=0) :
    4*read b (v^2)=read b (c^4) := by
  unfold read
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.pow_apply]
  linear_combination (2*v i+c i^2)*h i

/-- The remaining ten nonquadrature conditions and the coupled
residual for the two last trees. No inverses or domain hypotheses. -/
theorem fifteen_conditions (b c v w : Fin s→R) (A : (Fin s→R)→(Fin s→R))

    (h2 : ∀ i,b i*(2*v i-c i^2)=0)
    (h3 : ∀ i,b i*(3*w i-c i^3)=0)
    (hm2 : 3*read b (c^2)=1) (hm3 : 4*read b (c^3)=1)
    (hm4 : 5*read b (c^4)=1)
    (hd : ∀ f,read b (A f)+read b (c*f)=read b f) :
    6*read b v=1 ∧ 8*read b (c*v)=1 ∧ 10*read b (c^2*v)=1 ∧
    20*read b (v^2)=1 ∧ 12*read b w=1 ∧
    15*read b (c*w)=1 ∧ 20*read b (A (c^3))=1 ∧
    24*read b (A v)=1 ∧ 40*read b (A (c*v))=1 ∧
    60*read b (A w)=1 ∧
    (120*read b (A (A v))-1)+4*(30*read b (c*(A v))-1)=0 := by
  have h2a := weighted_mul b v (c^2) 2 h2 1
  have h2b := weighted_mul b v (c^2) 2 h2 c
  have h2c := weighted_mul b v (c^2) 2 h2 (c^2)
  have h3a := weighted_mul b w (c^3) 3 h3 1
  have h3b := weighted_mul b w (c^3) 3 h3 c
  rw [one_mul,one_mul] at h2a h3a
  rw [show c*c^2=c^3 by ring] at h2b
  rw [show c^2*c^2=c^4 by ring] at h2c
  rw [show c*c^3=c^4 by ring] at h3b
  have hBv : 6*read b v=1 := by linear_combination 3*h2a+hm2
  have hBcv : 8*read b (c*v)=1 := by linear_combination 4*h2b+hm3
  have hBc2v : 10*read b (c^2*v)=1 := by linear_combination 5*h2c+hm4
  have hBv2 : 20*read b (v^2)=1 := by
    linear_combination 5*weighted_square b v c h2+hm4
  have hBw : 12*read b w=1 := by linear_combination 4*h3a+hm3
  have hBcw : 15*read b (c*w)=1 := by linear_combination 5*h3b+hm4
  have hD3 := hd (c^3)
  rw [show c*c^3=c^4 by ring] at hD3
  have hD3' : 20*read b (A (c^3))=1 := by
    linear_combination 20*hD3+5*hm3-4*hm4
  have hDv : 24*read b (A v)=1 := by
    linear_combination 24*hd v+4*hBv-3*hBcv
  have hDcv := hd (c*v)
  rw [show c*(c*v)=c^2*v by ring] at hDcv
  have hDcv' : 40*read b (A (c*v))=1 := by
    linear_combination 40*hDcv+5*hBcv-4*hBc2v
  have hDw : 60*read b (A w)=1 := by
    linear_combination 60*hd w+5*hBw-4*hBcw
  refine ⟨hBv,hBcv,hBc2v,hBv2,hBw,hBcw,hD3',hDv,hDcv',hDw,?_⟩
  linear_combination 120*hd (A v)+5*hDv

#print axioms row_relation
#print axioms weighted_mul
#print axioms weighted_square
#print axioms fifteen_conditions
end RKResearch.Certified.PaidStageOrderThree
