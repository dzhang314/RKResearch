module

public import RKCert.ReviewedNative.GradedMarkedCellModel
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open Polynomial
variable {K R S : Type*} [CommRing R] [CommRing S]

theorem map_integer_read (f : R→+*S) (z : IntegerPolyRootReplay.ZP) (g : R) :
    f (IntegerPolyRootReplay.eval z g)=IntegerPolyRootReplay.eval z (f g) := by
  induction z with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons a l h=>simp [IntegerPolyRootReplay.eval,h]

theorem map_value (f : R→+*S) (s : Cell) (g x y : R) :
    f (value s g x y)=value s (f g) (f x) (f y) := by
  simp only [value,panel,map_add,map_mul,map_integer_read]

variable [Field K]
structure Box (p : (K[X])[X]) (a b : ℕ) : Prop where
  outer : p.natDegree≤b
  inner : ∀j,(p.coeff j).natDegree≤a

theorem Box.mono {p : (K[X])[X]} {a b c d : ℕ} (u : Box p a b)
    (x : a≤c) (y : b≤d) : Box p c d := ⟨u.outer.trans y,fun i=>(u.inner i).trans x⟩

theorem Box.plus {p q : (K[X])[X]} {a b : ℕ} (u : Box p a b) (v : Box q a b) :
    Box (p+q) a b := by
  refine ⟨natDegree_add_le_of_degree_le u.outer v.outer,fun i=>?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (u.inner i) (v.inner i)

theorem Box.minus {p q : (K[X])[X]} {a b : ℕ} (u : Box p a b) (v : Box q a b) :
    Box (p-q) a b := by
  refine ⟨(natDegree_sub_le ..).trans (max_le u.outer v.outer),fun i=>?_⟩
  rw [coeff_sub]
  exact (natDegree_sub_le ..).trans (max_le (u.inner i) (v.inner i))

theorem Box.times {p q : (K[X])[X]} {a b c d : ℕ} (u : Box p a b) (v : Box q c d) :
    Box (p*q) (a+c) (b+d) := by
  refine ⟨(natDegree_mul_le ..).trans (Nat.add_le_add u.outer v.outer),fun i=>?_⟩
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_mul_le ..).trans (Nat.add_le_add (u.inner j.1) (v.inner j.2))

theorem Box.coeff_constant (p : K[X]) : Box (C p) p.natDegree 0 := by
  refine ⟨by simp,fun j=>?_⟩
  cases j <;> simp

theorem Box.scalar (a : K) : Box (C (C a)) 0 0 := by simpa using Box.coeff_constant (C a)

theorem Box.inner_X : Box (C (X:K[X])) 1 0 := by simpa using Box.coeff_constant (X:K[X])

theorem Box.outer_X : Box (X:(K[X])[X]) 0 1 := by
  refine ⟨by simp,fun j=>?_⟩
  simp only [coeff_X]
  split_ifs <;> simp

theorem Box.panel_step {z : (K[X])[X]} {e : ℕ→(K[X])[X]} {a b c d : ℕ}
    (hz : Box z a b) (he : ∀i,Box (e i) c d) : Box (panel z e) (3*a+c) (3*b+d) := by
  have h2:=(he 2).mono (Nat.le_add_left c a) (Nat.le_add_left d b)
  have h1:=(he 1).mono (show c≤a+(a+c) by omega) (show d≤b+(b+d) by omega)
  have h0:=(he 0).mono (show c≤a+(a+(a+c)) by omega) (show d≤b+(b+(b+d)) by omega)
  have z0:=h0.plus (hz.times (h1.plus (hz.times (h2.plus (hz.times (he 3))))))
  exact z0.mono (by omega) (by omega)

theorem value_box (c : Cell) (g : K) :
    Box (value c (C (C g)) (C (X:K[X])) (X:(K[X])[X])) 3 3 := by
  unfold value
  apply Box.panel_step (a:=0) (b:=1) (c:=3) (d:=0) Box.outer_X
  intro j
  apply Box.panel_step (a:=1) (b:=0) (c:=0) (d:=0) Box.inner_X
  intro i
  rw [←map_integer_read C,←map_integer_read C]
  exact Box.scalar _

end RKResearch.Certified.Graded.DepthEight.MarkedCell
