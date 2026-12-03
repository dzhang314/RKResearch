module

public import RKCert.ReviewedNative.GradedPathHeightWindows
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Wedges
open Profile
open scoped Matrix BigOperators

variable {I R : Type*} [Fintype I] [CommRing R]

def columnWedge (w x y : I→R) : I→R := fun j=>(w ⬝ᵥ y)*x j-(w ⬝ᵥ x)*y j
def rowWedge (u v z : I→R) : I→R := fun j=>(v ⬝ᵥ z)*u j-(u ⬝ᵥ z)*v j

variable {N : Matrix I I R} {b : I→R} {H : ℕ} (D : Profile N b H)

/-- A calibration wedge passes a singleton with no pivot assumption,
even if both original pairings vanish. -/
theorem column_pass {k : ℕ} {i : I} (one : D.Alone k i) {w x y : I→R}
    (hw : D.Row k w) (hx : D.Col k x) (hy : D.Col k y) : D.Col (k+1) (columnWedge w x y) := by
  intro j aj live
  by_contra! low
  by_cases eq : D.level j=k
  · obtain rfl:=one.2.2 j aj eq
    apply live
    rw [columnWedge,D.singleton_dot one hw hy,D.singleton_dot one hw hx]
    ring
  · have hz : x j=0:=by by_contra nz;have h:=hx j aj nz;omega
    have ky : y j=0:=by by_contra nz;have h:=hy j aj nz;omega
    exact live (by simp [columnWedge,hz,ky])

theorem row_pass {k : ℕ} {i : I} (one : D.Alone (k+1) i) {u v z : I→R}
    (hu : D.Row (k+1) u) (hv : D.Row (k+1) v) (hz : D.Col (k+1) z) : D.Row k (rowWedge u v z) := by
  intro j live
  have nonzero : u j≠0 ∨ v j≠0:=by
    by_contra! bad
    exact live (by simp [rowWedge,bad.1,bad.2])
  have aj : D.active j ∧ D.level j≤k+1:=nonzero.elim (hu j) (hv j)
  refine ⟨aj.1,?_⟩
  by_contra! high
  obtain rfl:=one.2.2 j aj.1 (by omega)
  apply live
  rw [rowWedge,D.singleton_dot one hv hz,D.singleton_dot one hu hz]
  ring

omit [Fintype I] in
theorem disjoint_point {k : ℕ} {u v : I→R} (hu : D.Row k u) (hv : D.Col (k+1) v)
    (i : I) : u i*v i=0 := by
  by_cases uz : u i=0
  · rw [uz,zero_mul]
  by_cases vz : v i=0
  · rw [vz,mul_zero]
  obtain ⟨a,up⟩:=hu i uz
  have lo:=hv i a vz
  omega

def pair (m u x : I→R) : R:=u ⬝ᵥ (fun i=>m i*x i)
def form (p a q b s00 s10 s01 s11 : R) : R:=
  p*q*s00-a*q*s10-p*b*s01+a*b*s11

theorem pair_formula (p a q b : R) (m u v x y : I→R) :
    pair m (fun i=>q*u i-b*v i) (fun i=>p*x i-a*y i)=
      form p a q b (pair m u x) (pair m u y) (pair m v x) (pair m v y) := by
  simp only [pair,dotProduct,form,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem skew_zero {k : ℕ} {i j : I} (atK : D.Alone k i) (atNext : D.Alone (k+1) j)
    {w x y u v z : I→R} (hw : D.Row k w) (hx : D.Col k x) (hy : D.Col k y)
    (hu : D.Row (k+1) u) (hv : D.Row (k+1) v) (hz : D.Col (k+1) z) (m : I→R) :
    form (w ⬝ᵥ y) (w ⬝ᵥ x) (v ⬝ᵥ z) (u ⬝ᵥ z) (pair m u x) (pair m u y) (pair m v x) (pair m v y)=0 := by
  rw [←pair_formula]
  change (rowWedge u v z) ⬝ᵥ (fun i=>m i*(columnWedge w x y i))=0
  apply Finset.sum_eq_zero
  intro l _
  have t:=disjoint_point D (row_pass D atNext hu hv hz) (column_pass D atK hw hx hy) l
  rw [mul_left_comm (rowWedge u v z l) (m l),t,mul_zero]

end RKResearch.Certified.GradedPathHeight.Wedges
