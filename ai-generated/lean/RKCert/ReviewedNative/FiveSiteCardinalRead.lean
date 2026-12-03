module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
/-! A four-factor cardinal test on five physical labels. Repeated abscissae,
zero masses and rings with zero divisors are allowed. -/
namespace RKResearch.Certified.FiveSiteCardinal

open scoped BigOperators
variable {R : Type*} [CommRing R]

def moment (w c : Fin 5 → R) (k : ℕ) : R := ∑ j, w j * c j ^ k

def readFour (a b c d : R) (M : ℕ → R) : R :=
  (a*b*c*d)*M 0 -(a*b*c+a*b*d+a*c*d+b*c*d)*M 1+
    (a*b+a*c+a*d+b*c+b*d+c*d)*M 2 -(a+b+c+d)*M 3+M 4

def valueFour (a b c d z : R) : R := (z-a)*(z-b)*(z-c)*(z-d)

def corner (c : Fin 5 → R) (i : Fin 5) (z : R) : R :=
  valueFour (c (i+1)) (c (i+2)) (c (i+3)) (c (i+4)) z

def readCorner (c : Fin 5 → R) (i : Fin 5) (M : ℕ → R) : R :=
  readFour (c (i+1)) (c (i+2)) (c (i+3)) (c (i+4)) M

theorem read_four_moments (a b c d : R) (w z : Fin 5 → R) :
    readFour a b c d (moment w z)=∑ j,w j*valueFour a b c d (z j) := by
  unfold readFour moment
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold valueFour
  ring

theorem corner_off (c : Fin 5 → R) {i j : Fin 5} (ne : j≠i) : corner c i (c j)=0 := by
  have cases : ∀ i j : Fin 5,j≠i → j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 := by decide
  rcases cases i j ne with rfl|rfl|rfl|rfl <;> simp [corner,valueFour]

theorem read_corner_moments (w c : Fin 5 → R) (i : Fin 5) :
    readCorner c i (moment w c)=w i*corner c i (c i) := by
  rw [readCorner,read_four_moments]
  change (∑ j,w j*corner c i (c j))=_
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ ne=>by rw [corner_off c ne,mul_zero])

def total (c : Fin 5 → R) := c 0+c 1+c 2+c 3+c 4

theorem sum_others (c : Fin 5 → R) (i : Fin 5) :
    c (i+1)+c (i+2)+c (i+3)+c (i+4)=total c-c i := by
  have cases : ∀ i : Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;>
    change _=c 0+c 1+c 2+c 3+c 4-_ <;>
    norm_num [Fin.reduceAdd] <;> ring

/-- Three vanishing weighted moments leave an affine value at each node;
neither distinctness nor an inverse Vandermonde is used. -/
theorem affine_corner (v c : Fin 5 → R) (h0 : moment v c 0=0)
    (h1 : moment v c 1=0) (h2 : moment v c 2=0) (i : Fin 5) :
    v i*corner c i (c i)=moment v c 4-total c*moment v c 3+c i*moment v c 3 := by
  rw [←read_corner_moments,readCorner,readFour,h0,h1,h2,sum_others]
  ring

end RKResearch.Certified.FiveSiteCardinal
