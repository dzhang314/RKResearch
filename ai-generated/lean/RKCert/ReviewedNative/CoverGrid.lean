module
public import RKCert.ReviewedNative.UnivariateDyadic
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
namespace RKResearch.Certified.CoverGrid
open scoped BigOperators Matrix Classical Polynomial
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

/-- Tensor-product interpolation separates all coordinatewise bounded
coefficient families. No derivative, factorial or separability is used. -/
theorem grid_injective {ι : Type*} [Fintype ι]
    (x : Fin d→K) (hx : Function.Injective x)
    (c : (ι→Fin d)→K)
    (hz : ∀ z : ι→Fin d, (∑ a,c a*∏ i,x (z i)^(a i).val)=0) :
    c=0 := by
  classical
  let W := (Matrix.vandermonde x)⁻¹
  have hV : W * Matrix.vandermonde x=1 := Matrix.nonsing_inv_mul (Matrix.vandermonde x)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  have hδ (a b : Fin d) : (∑ j,W a j*x j^b.val)=if a=b then 1 else 0 := by
    have h := congrFun (congrFun hV a) b
    simpa [Matrix.mul_apply,Matrix.vandermonde,Matrix.one_apply] using h
  have hprod (a b : ι→Fin d) :
      (∑ z : ι→Fin d,(∏ i,W (a i) (z i))*(∏ i,x (z i)^(b i).val))=
        if a=b then 1 else 0 := by
    simp_rw [←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (i : ι) (j : Fin d)=>W (a i) j*x j^(b i).val)]
    simp_rw [hδ]
    by_cases h : a=b
    · subst b; simp
    · rw [if_neg h]
      have hh : ∃ i,a i≠b i := by
        by_contra! hn
        exact h (funext hn)
      obtain ⟨i,hi⟩:=hh
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  funext a
  change c a=0
  calc
    c a = ∑ b,c b*(if a=b then 1 else 0) := by simp
    _ = ∑ b,c b*(∑ z : ι→Fin d,(∏ i,W (a i) (z i))*(∏ i,x (z i)^(b i).val)) := by
      simp_rw [hprod]
    _ = ∑ z : ι→Fin d,(∏ i,W (a i) (z i))*(∑ b,c b*∏ i,x (z i)^(b i).val) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = 0 := by simp [hz]
/-- The rows of the tensor grid realize every prescribed coefficient
profile on the bounded exponent vectors by a linear combination.
This is the transpose of the same interpolation test, not a second
Vandermonde argument. -/
theorem grid_rows_surjective {ι : Type*} [Fintype ι]
    (x : Fin d → K) (hx : Function.Injective x) (f : (ι → Fin d) → K) :
    ∃ w : (ι → Fin d) → K, ∀ a : ι → Fin d,
      (∑ z, w z * ∏ i, x (z i)^(a i).val) = f a := by
  classical
  let M : Matrix (ι → Fin d) (ι → Fin d) K :=
    fun z a => ∏ i, x (z i)^(a i).val
  have hinj : Function.Injective M.mulVec := by
    intro u v h
    have hzero : M *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,h,sub_self]
    have hz (z : ι → Fin d) : (∑ a, (u-v) a * ∏ i, x (z i)^(a i).val) = 0 := by
      simpa [M,Matrix.mulVec,dotProduct,mul_comm] using congrFun hzero z
    exact sub_eq_zero.mp (grid_injective x hx (u-v) hz)
  obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj) f
  exact ⟨w,fun a => by simpa [M,Matrix.vecMul,dotProduct] using congrFun hw a⟩

/-- Grid evaluation detects every coefficient of an M-adic normal form,
provided the chosen coefficient representatives have nonzero residue
unless they are zero. This is the algebraic heart of the local cover. -/
theorem graded_grid_injective {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]
    (φ : R→+*K) (M : R) (hM : M≠0) (hφ : φ M=0)
    (x : Fin d→R) (hx : Function.Injective (φ∘x))
    (N : ℕ) (c : Fin N→(ι→Fin d)→R)
    (hc : ∀ n a,φ (c n a)=0→c n a=0)
    (hz : ∀ z : ι→Fin d,M^N ∣
       ∑ n : Fin N,M^n.val*(∑ a,c n a*∏ i,x (z i)^(a i).val)) :
    c=0 := by
  classical
  induction N with
  | zero => funext n; exact Fin.elim0 n
  | succ N ih =>
    have hhead (z : ι→Fin d) :
        (∑ a,φ (c 0 a)*∏ i,φ (x (z i))^(a i).val)=0 := by
      obtain ⟨q,hq⟩:=hz z
      have h:=congrArg φ hq
      rw [Fin.sum_univ_succ] at h
      simp only [map_add,map_mul,map_pow,map_sum,map_prod,Fin.val_zero,pow_zero,
        one_mul,Fin.val_succ,hφ,zero_pow (Nat.succ_ne_zero _),zero_mul,Finset.sum_const_zero,
        add_zero] at h
      exact h
    have h0 : ∀ a,c 0 a=0 := by
      have h := grid_injective (φ∘x) hx (fun a=>φ (c 0 a)) hhead
      exact fun a=>hc 0 a (congrFun h a)
    have htail (z : ι→Fin d) : M^N ∣
        ∑ n : Fin N,M^n.val*(∑ a,c n.succ a*∏ i,x (z i)^(a i).val) := by
      have h := hz z
      rw [Fin.sum_univ_succ] at h
      simp only [h0,zero_mul,Finset.sum_const_zero,mul_zero,zero_add,Fin.val_succ] at h
      simp_rw [pow_succ',mul_assoc] at h
      rw [←Finset.mul_sum] at h
      exact (mul_dvd_mul_iff_left hM).mp h
    have ht := ih (fun n=>c n.succ) (fun n a=>hc n.succ a) htail
    funext n a
    refine Fin.cases ?_ (fun n=>?_) n
    · exact h0 a
    · exact congrFun (congrFun ht n) a

open Polynomial in
/-- Monic division produces the finite normal-form expansion used in
the cover proof, including inseparable defining polynomials. -/
theorem exists_madic_expansion (M f : K[X]) (hM : M.Monic) (N : ℕ) :
    ∃ q : K[X],∃ c : Fin N→K[X],
      (∀ n,(c n).degree<M.degree) ∧
        f=M^N*q+∑ n,M^n.val*c n := by
  induction N generalizing f with
  | zero =>
    exact ⟨f,fun _=>0,fun n=>Fin.elim0 n,by simp⟩
  | succ N ih =>
    obtain ⟨q,c,hc,he⟩:=ih (f /ₘ M)
    refine ⟨q,Fin.cons (f %ₘ M) c,fun n=>Fin.cases (degree_modByMonic_lt _ hM) hc n,?_⟩
    calc
      f = f %ₘ M+M*(f /ₘ M) := (modByMonic_add_div f M).symm
      _ = _ := by
        rw [he,Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
        rw [mul_add,pow_succ',mul_assoc,Finset.mul_sum]
        simp_rw [pow_succ',mul_assoc]
        abel

open Polynomial in
/-- Low-degree remainders are faithful representatives modulo a monic
defining polynomial. -/
theorem remainder_ne_zero_of_dvd (M f : K[X]) (hM : M.Monic)
    (hd : f.degree<M.degree) (h : M∣f) : f=0 := by
  have hz := (modByMonic_eq_zero_iff_dvd hM).mpr h
  rwa [(modByMonic_eq_self_iff hM).mpr hd] at hz

end
end RKResearch.Certified.CoverGrid
