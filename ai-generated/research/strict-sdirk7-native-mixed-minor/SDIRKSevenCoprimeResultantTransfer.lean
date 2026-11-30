module
public import SDIRKSevenCoefficientResultant
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # From a small verified residue Bézout identity to genuine fixed-size
    common-root rejection, without computing the large determinant -/
namespace RKResearch.Certified.CoefficientResultant

open Polynomial Module
open scoped Matrix BigOperators

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

lemma ofFn_bounded {n : ℕ} (a : Fin (n+1) → F) :
    (Polynomial.ofFn (n+1) a).natDegree≤n :=
  Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (by omega) _)

lemma ofFn_degree_exact {n : ℕ} (a : Fin (n+1) → F) (nz : a (Fin.last n)≠0) :
    (Polynomial.ofFn (n+1) a).natDegree=n := by
  apply le_antisymm (ofFn_bounded a)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Polynomial.ofFn_coeff_eq_val_of_lt a (Nat.lt_succ_self n)]
  exact nz

lemma coeff_poly_mul_shift {n : ℕ} (a : Fin (n+1) → F) (r : F) (s j : ℕ) :
    (Polynomial.ofFn (n+1) a*Polynomial.monomial s r).coeff j=
      shiftedCoeff a s j*r := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial,← mul_assoc,Polynomial.coeff_mul_X_pow']
  by_cases hs : s≤j
  · rw [ite_eq_left hs, Polynomial.coeff_mul_C,shiftedCoeff]
    by_cases hj : j≤s+n
    · rw [dite_eq_left ⟨hs,hj⟩,Polynomial.ofFn_coeff_eq_val_of_lt a (by omega)]
    · rw [dite_eq_right (fun t => hj t.2),Polynomial.ofFn_coeff_eq_zero_of_ge a (by omega),zero_mul]
  · rw [ite_eq_right hs,shiftedCoeff,dite_eq_right (fun t => hs t.1),zero_mul]

omit [DecidableEq F] in
private lemma sum_coeff_map {ι : Type*} (s : Finset ι) (f : ι → Polynomial F) (j : ℕ) :
    (∑ i ∈ s,f i).coeff j=∑ i ∈ s,(f i).coeff j :=
  map_sum (Polynomial.lcoeff F j) f s

/-- The fixed coefficient map is the transpose of the shifted row matrix. -/
lemma sylvester_coeff_relation {d e : ℕ}
    (a : Fin (d+1) → F) (b : Fin (e+1) → F) (y : Fin (d+e) → F) (j : Fin (d+e)) :
    (Polynomial.ofFn (e+1) b * Polynomial.ofFn d (fun i => y (i.castAdd e)) +
      Polynomial.ofFn (d+1) a * Polynomial.ofFn e (fun i => y (i.natAdd d))).coeff j.val =
      ((fixedSylvester a b).transpose *ᵥ y) j := by
  rw [Polynomial.ofFn_eq_sum_monomial (fun i : Fin d => y (i.castAdd e)),
    Polynomial.ofFn_eq_sum_monomial (fun i : Fin e => y (i.natAdd d))]
  simp only [Finset.mul_sum,Polynomial.coeff_add,sum_coeff_map,
    coeff_poly_mul_shift,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_add,
    fixedSylvester,Fin.addCases_left,Fin.addCases_right]

omit [DecidableEq F] in
private theorem det_ne_of_injective_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (inj : Function.Injective (Matrix.mulVecLin M)) : M.det≠0 := by
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank F (Fin n→F)=finrank F (Fin n→F) from rfl)).mp inj
  choose col hc using (fun j : Fin n => sur (Pi.single j (1:F)))
  let R : Matrix (Fin n) (Fin n) F := fun i j => col j i
  have inv : M*R=1 := by
    ext i j
    change (M *ᵥ col j) i=(1:Matrix (Fin n) (Fin n) F) i j
    have h := congrFun (hc j) i
    change (M *ᵥ col j) i=(Pi.single j (1:F) : Fin n→F) i at h
    rw [h,Pi.single_apply,Matrix.one_apply]
  have e := congrArg Matrix.det inv
  rw [Matrix.det_mul,Matrix.det_one] at e
  intro hz
  rw [hz,zero_mul] at e
  exact zero_ne_one e

/-- A genuine coprime pair whose prescribed leading coefficients survive
has a nonzero fixed resultant. The degree guards avoid silently
discarding a zero leading column in the residue matrix. -/
theorem fixedResultant_ne_zero_of_coprime {d e : ℕ}
    (a : Fin (d+1) → F) (b : Fin (e+1) → F) (d0 : 0<d) (e0 : 0<e)
    (la : a (Fin.last d)≠0) (lb : b (Fin.last e)≠0)
    (coprime : IsCoprime (Polynomial.ofFn (d+1) a) (Polynomial.ofFn (e+1) b)) :
    fixedResultant a b≠0 := by
  let p := Polynomial.ofFn (d+1) a
  let q := Polynomial.ofFn (e+1) b
  let M := fixedSylvester a b
  have pd : p.natDegree=d := ofFn_degree_exact a la
  have qd : q.natDegree=e := ofFn_degree_exact b lb
  have inj : Function.Injective (Matrix.mulVecLin M.transpose) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    let U := Polynomial.ofFn d (fun i => y (i.castAdd e))
    let V := Polynomial.ofFn e (fun i => y (i.natAdd d))
    have ud : U.natDegree<d := Polynomial.ofFn_natDegree_lt d0 _
    have vd : V.natDegree<e := Polynomial.ofFn_natDegree_lt e0 _
    have D : (q*U+p*V).natDegree<d+e := by
      have u := Polynomial.natDegree_mul_le (p:=q) (q:=U)
      have v := Polynomial.natDegree_mul_le (p:=p) (q:=V)
      have u' : (q*U).natDegree<d+e := by omega
      have v' : (p*V).natDegree<d+e := by omega
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt_iff.mpr ⟨u',v'⟩)
    have rel : q*U+p*V=0 := by
      ext n
      by_cases h : n<d+e
      · have v := congrFun hy (⟨n,h⟩:Fin (d+e))
        change (M.transpose *ᵥ y) (⟨n,h⟩:Fin (d+e))=0 at v
        change (q*U+p*V).coeff n=0
        exact (sylvester_coeff_relation a b y ⟨n,h⟩).trans v
      · rw [Polynomial.coeff_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have udiv : p ∣ U := coprime.dvd_of_dvd_mul_left ⟨-V,by linear_combination rel⟩
    have vdiv : q ∣ V := coprime.symm.dvd_of_dvd_mul_left ⟨-U,by linear_combination rel⟩
    have uz : U=0 := by
      by_contra h
      have c := Polynomial.natDegree_le_of_dvd udiv h
      omega
    have vz : V=0 := by
      by_contra h
      have c := Polynomial.natDegree_le_of_dvd vdiv h
      omega
    have u0 : (fun i : Fin d => y (i.castAdd e))=0 :=
      Polynomial.injective_ofFn d (uz.trans (Polynomial.ofFn_zero d).symm)
    have v0 : (fun i : Fin e => y (i.natAdd d))=0 :=
      Polynomial.injective_ofFn e (vz.trans (Polynomial.ofFn_zero e).symm)
    funext i
    induction i using Fin.addCases
    · exact congrFun u0 _
    · exact congrFun v0 _
  have h := det_ne_of_injective_mulVec M.transpose inj
  rwa [Matrix.det_transpose] at h

variable {R K : Type*} [CommRing R] [CommRing K]

/-- A small residue Bézout pair plus both preserved degrees serves as a
fixed-resultant certificate over any injective coefficient extension. -/
theorem no_common_root_of_residue_coprime {d e : ℕ}
    (a : Fin (d+1) → R) (b : Fin (e+1) → R) (d0 : 0<d) (e0 : 0<e)
    (residue : R →+* F) (embed : R →+* K) (emb : Function.Injective embed)
    (la : residue (a (Fin.last d))≠0) (lb : residue (b (Fin.last e))≠0)
    (coprime : IsCoprime (Polynomial.ofFn (d+1) (fun i => residue (a i)))
      (Polynomial.ofFn (e+1) (fun i => residue (b i)))) (x : K) :
    ¬ (evalCoeffs (fun i => embed (a i)) x=0 ∧ evalCoeffs (fun i => embed (b i)) x=0) :=
  no_common_root_of_residue_resultant a b (by omega) residue embed emb
    (fixedResultant_ne_zero_of_coprime _ _ d0 e0 la lb coprime) x

#print axioms fixedResultant_ne_zero_of_coprime
#print axioms no_common_root_of_residue_coprime

end
end RKResearch.Certified.CoefficientResultant
end
