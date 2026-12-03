module

public import RKCert.ReviewedNative.GradedSylvesterEvaluationRows
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace RKResearch.Certified.PaddedProjection
open Polynomial Matrix
variable {K : Type*} [Field K]

/-- Distinct divisible rows pay independent powers, not just a single
zero of the determinant. -/
theorem rows_pay {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (M : Matrix I I R) (s : Finset I) (p : R) (h : ∀i∈s,∀j,p∣M i j) :
    p^s.card ∣ M.det := by
  classical
  let d (i : I) : R:=if i∈s then p else 1
  have allD (i j : I) : d i∣M i j:=by
    by_cases z : i∈s
    · simpa only [d,ite_eq_left z] using h i z j
    · simpa only [d,ite_eq_right z] using one_dvd (M i j)
  choose q hq using allD
  have src : M=Matrix.of (fun i j=>d i*q i j):=Matrix.ext fun i j=>hq i j
  have pr : (∏i,d i)=p^s.card:=by simp [d]
  refine ⟨(Matrix.of q).det,?_⟩
  rw [←pr,src]
  simpa only [Matrix.of_apply] using Matrix.det_mul_column d (Matrix.of q)

/-- Extend the actual distinct fibre values to a full Vandermonde
basis. The extension need not correspond to any actual common roots. -/
theorem fibre_pays [Infinite K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K[X])
    (x : K) (s : Finset K) (small : s.card≤n)
    (hit : ∀y∈s,∀j, (∑i : Fin n,y^(i:ℕ)*(A i j).eval x)=0) :
    (X-C x)^s.card∣A.det := by
  classical
  obtain ⟨t,inc,hsize⟩:=Infinite.exists_superset_card_eq s n small
  let e : t ≃ Fin n:=Finset.equivFinOfCardEq hsize
  let v (i : Fin n) : K:=(e.symm i).1
  have inj : Function.Injective v:=Subtype.val_injective.comp e.symm.injective
  let L : Matrix (Fin n) (Fin n) K[X]:=C.mapMatrix (Matrix.vandermonde v)
  have unit : IsUnit L.det:=by
    change IsUnit (C.mapMatrix (Matrix.vandermonde v)).det
    rw [←RingHom.map_det,isUnit_C]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  let u : Finset (Fin n):=Finset.univ.filter (fun i=>v i∈s)
  have mem (i : Fin n) : i∈u ↔ v i∈s:=by simp [u]
  have cnt : u.card=s.card:=by
    apply Finset.card_bij (fun i _=>v i) (fun i h=>(mem i).mp h)
    · exact fun _ _ _ _ eq=>inj eq
    · intro a z
      let w : t:=⟨a,inc z⟩
      have eq : v (e w)=a:=congrArg Subtype.val (e.symm_apply_apply w)
      exact ⟨e w,(mem _).mpr (eq ▸ z),eq⟩
  have row :=rows_pay (L*A) u (X-C x) (by
    intro i hi j
    apply dvd_iff_isRoot.mpr
    change ((L*A) i j).eval x=0
    simp only [Matrix.mul_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,L,
      RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.vandermonde_apply,Polynomial.eval_C]
    exact hit _ ((mem i).mp hi) j)
  rw [cnt,Matrix.det_mul] at row
  exact unit.dvd_mul_left.mp row

end RKResearch.Certified.PaddedProjection
