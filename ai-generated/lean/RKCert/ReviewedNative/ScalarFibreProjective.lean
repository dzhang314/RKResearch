module

public import RKCert.ReviewedNative.ScalarFibreCircuit
import Mathlib.Tactic.Ring

@[expose] public section

/-! Projective presentation of a measured scalar by a numerator and denominator.
The denominator is not assumed nonzero, and no inverse is used in a linear solve. -/
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Projective

variable {A K Q : Type*} [CommRing A] [CommRing K] [CommRing Q]

def Tracks (f : A →+* K) (q : A →+* Q) (x : K) (N D : Q) : Prop :=
  ∃ n d : A, f d * x = f n ∧ q n=N ∧ q d=D

variable {f : A →+* K} {q : A →+* Q} {x y z : K} {a b c d : Q}

theorem from_source (f : A →+* K) (q : A →+* Q) (n : A) : Tracks f q (f n) (q n) 1 :=
  ⟨n,1,by rw [map_one,one_mul],rfl,map_one q⟩

theorem add (u : Tracks f q x a b) (v : Tracks f q y c d) :
    Tracks f q (x+y) (a*d+b*c) (b*d) := by
  obtain ⟨A,B,h,rfl,rfl⟩ := u
  obtain ⟨C,D,k,rfl,rfl⟩ := v
  refine ⟨A*D+B*C,B*D,?_,by simp,by simp⟩
  rw [map_add,map_mul,map_mul,map_mul,← h,← k]
  ring

theorem neg (u : Tracks f q x a b) : Tracks f q (-x) (-a) b := by
  obtain ⟨A,B,h,rfl,rfl⟩ := u
  exact ⟨-A,B,by rw [map_neg,mul_neg,h],map_neg q A,rfl⟩

theorem mul (u : Tracks f q x a b) (v : Tracks f q y c d) :
    Tracks f q (x*y) (a*c) (b*d) := by
  obtain ⟨A,B,h,rfl,rfl⟩ := u
  obtain ⟨C,D,k,rfl,rfl⟩ := v
  refine ⟨A*C,B*D,?_,map_mul q A C,map_mul q B D⟩
  rw [map_mul,map_mul,← h,← k]
  ring

/-- A true scalar equation gives a presentation of its unknown even when coefficients vanish. -/
theorem linear_solve (u : Tracks f q x a b) (v : Tracks f q y c d) (equation : x*z=y) :
    Tracks f q z (c*b) (a*d) := by
  obtain ⟨A,B,h,rfl,rfl⟩ := u
  obtain ⟨C,D,k,rfl,rfl⟩ := v
  refine ⟨C*B,A*D,?_,map_mul q C B,map_mul q A D⟩
  calc
    f (A*D)*z = f B*(f D*(x*z)) := by rw [map_mul,← h]; ring
    _ = f (C*B) := by rw [equation,k,map_mul,mul_comm]

/-- A unit numerator excludes physical zero, even with no condition on the denominator. -/
theorem ne_zero (h : Tracks f q x a b) (reflects : ∀ w,IsUnit (q w) → f w ≠ 0)
    (unit : IsUnit a) : x ≠ 0 := by
  obtain ⟨n,d,e,rfl,_⟩ := h
  intro zero
  exact reflects n unit (by rw [← e,zero,mul_zero])

theorem ne_zero_of_product (h : Tracks f q x a b) (reflects : ∀ w,IsUnit (q w) → f w ≠ 0)
    (xs : List Q) (mem : a ∈ xs) (unit : IsUnit xs.prod) : x ≠ 0 :=
  ne_zero h reflects (isUnit_of_dvd_unit (List.dvd_prod mem) unit)

open Polynomial in
theorem ne_zero_on_fibre {R S T : Type*} [CommRing R] [CommRing S] [IsDomain S] [CommRing T]
    (ρ : R →+* S) (ι : R →+* T) (faithful : Function.Injective ι) (D : R[X])
    (deg : D.natDegree ≠ 0) (top : ρ D.leadingCoeff ≠ 0) (g : T) (root : D.eval₂ ι g=0)
    {x : T} {a b : AdjoinRoot (D.map ρ)}
    (h : Tracks (eval₂RingHom ι g) ((AdjoinRoot.mk (D.map ρ)).comp (mapRingHom ρ)) x a b)
    (xs : List (AdjoinRoot (D.map ρ))) (mem : a ∈ xs) (product : IsUnit xs.prod) : x ≠ 0 :=
  ne_zero_of_product h (fun w u => eval_ne_zero_of_isUnit_mk ρ ι faithful D w deg top g root u)
    xs mem product

end RKResearch.Certified.Graded.ScalarFibreReduction.Projective
