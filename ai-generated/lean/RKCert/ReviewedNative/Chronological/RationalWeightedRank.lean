module
public import RKCert.ReviewedNative.Chronological.BirkhoffRolle
public import RKCert.ReviewedNative.Chronological.SquareCircuitWeighted
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Determinant
public import RKCert.ReviewedNative.Chronological.DenseCircuit

@[expose] public section
namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial Matrix
open scoped Polynomial BigOperators
noncomputable section
open Classical

def triangularWidth (d : ℕ) : ℕ := d*(d+1)/2
abbrev TriangularIndex (d : ℕ) := Σ j : Fin d, Fin (j.val+1)

theorem triangularIndex_card (d : ℕ) : Fintype.card (TriangularIndex d)=triangularWidth d := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n=>n+1)]
  rw [Finset.sum_add_distrib,Finset.sum_range_id]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,triangularWidth]
  have h : d*(d+1)=d*(d-1)+2*d := by
    by_cases hd : d=0
    · simp [hd]
    · rw [show d+1=d-1+2 by omega,Nat.mul_add]; ring
  rw [h]
  change d*(d-1)/2+d=(d*(d-1)+2*d)/2
  omega

def triangularIndexEquiv (d : ℕ) : TriangularIndex d ≃ Fin (triangularWidth d) :=
  Fintype.equivOfCardEq (by rw [triangularIndex_card,Fintype.card_fin])

def birkhoffMatrix (d : ℕ) : Matrix (Fin (triangularWidth d)) (Fin (triangularWidth d)) ℚ :=
  fun a m=>
    let ji := (triangularIndexEquiv d).symm a
    ((derivative^[ji.1.val]) (X^m.val)).eval (ji.2.val:ℚ)

theorem triangularWidth_pos {d : ℕ} (hd : 0<d) : 0<triangularWidth d := by
  unfold triangularWidth
  have h : 1≤d := by omega
  have := Nat.mul_le_mul h (show 2≤d+1 by omega)
  omega

theorem birkhoffMatrix_det_ne_zero (d : ℕ) (hd : 0<d) : (birkhoffMatrix d).det≠0 := by
  rw [←LinearMap.det_toLin',ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,Matrix.toLin'_apply',
    Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  let P := (degreeLTEquiv ℚ (triangularWidth d)).symm v
  have hPdegree : P.val.natDegree<triangularWidth d := by
    by_cases hz : P.val=0
    · rw [hz,natDegree_zero]; exact triangularWidth_pos hd
    · rw [natDegree_lt_iff_degree_lt hz]
      exact mem_degreeLT.mp P.prop
  have hsum : P.val=∑ m : Fin (triangularWidth d), monomial m.val (v m) := rfl
  have hjet (i j : ℕ) (hij : i≤j) (hj : j<d) :
      ((derivative^[j]) P.val).eval (i:ℚ)=0 := by
    let a : TriangularIndex d := ⟨⟨j,hj⟩,⟨i,by change i<j+1; omega⟩⟩
    have hm := congrFun hv (triangularIndexEquiv d a)
    change (∑ m : Fin (triangularWidth d),
      (birkhoffMatrix d) (triangularIndexEquiv d a) m*v m)=0 at hm
    have hmat (m : Fin (triangularWidth d)) :
        birkhoffMatrix d (triangularIndexEquiv d a) m =
          ((derivative^[j]) (X^m.val)).eval (i:ℚ) := by
      unfold birkhoffMatrix
      rw [Equiv.symm_apply_apply]
    simp_rw [hmat] at hm
    rw [hsum]
    simp_rw [←Module.End.pow_apply,map_sum,eval_finsetSum,←C_mul_X_pow_eq_monomial,
      ←smul_eq_C_mul,map_smul,eval_smul,smul_eq_mul,Module.End.pow_apply]
    simpa only [mul_comm] using hm
  have hz := rational_birkhoff_polynomial_zero d hd P.val hPdegree hjet
  have hP : P=0 := Subtype.ext hz
  have h := congrArg (degreeLTEquiv ℚ (triangularWidth d)) hP
  simpa only [P,LinearEquiv.apply_symm_apply,map_zero] using h

/-- Cardinal polynomial for the first j+1 integer sites. -/
def rationalCardinal (j i : ℕ) : ℚ[X] :=
  Lagrange.basis (Finset.range (j+1)) (fun n : ℕ=>(n:ℚ)) i

theorem rationalCardinal_self {j i : ℕ} (hi : i≤j) :
    (rationalCardinal j i).eval (i:ℚ)=1 := by
  exact Lagrange.eval_basis_self (Nat.cast_injective.injOn) (Finset.mem_range.mpr (by omega))

theorem rationalCardinal_other {j i l : ℕ} (hl : l≤j) (hne : i≠l) :
    (rationalCardinal j i).eval (l:ℚ)=0 := by
  exact Lagrange.eval_basis_of_ne hne (Finset.mem_range.mpr (by omega))

theorem rationalCardinal_degree {j i : ℕ} (hi : i≤j) :
    (rationalCardinal j i).natDegree=j := by
  unfold rationalCardinal
  rw [Lagrange.natDegree_basis Nat.cast_injective.injOn (Finset.mem_range.mpr (by omega)),
    Finset.card_range,Nat.add_sub_cancel]

/-- After changing to the triangular cardinal bases and dividing each row
by its geometric weight, the weighted derivative matrix is polynomial in
the weight parameter. Its constant term is the Birkhoff matrix. -/
def perturbedBirkhoff (d : ℕ) :
    Matrix (Fin (triangularWidth d)) (Fin (triangularWidth d)) ℚ[X] :=
  fun a m=>
    let ji := (triangularIndexEquiv d).symm a
    ∑ l ∈ Finset.range d,
      C ((rationalCardinal ji.1.val ji.2.val).eval (l:ℚ)*
        ((derivative^[ji.1.val]) (X^m.val)).eval (l:ℚ)) * X^(l-ji.2.val)

theorem perturbedBirkhoff_eval_zero (d : ℕ) :
    (perturbedBirkhoff d).map (evalRingHom 0)=birkhoffMatrix d := by
  ext a m
  let ji := (triangularIndexEquiv d).symm a
  have hi : ji.2.val≤ji.1.val := by have := ji.2.isLt; omega
  have hj : ji.1.val<d := ji.1.isLt
  change (∑ l ∈ Finset.range d,
      C ((rationalCardinal ji.1.val ji.2.val).eval (l:ℚ)*
        ((derivative^[ji.1.val]) (X^m.val)).eval (l:ℚ)) * X^(l-ji.2.val)).eval 0=
    ((derivative^[ji.1.val]) (X^m.val)).eval (ji.2.val:ℚ)
  rw [eval_finsetSum,Finset.sum_eq_single ji.2.val]
  · simp [rationalCardinal_self hi]
  · intro l hl hne
    by_cases h : ji.2.val<l
    · simp [show l-ji.2.val≠0 by omega]
    · simp [rationalCardinal_other (j:=ji.1.val) (i:=ji.2.val) (l:=l) (by omega) hne.symm]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem exists_rational_perturbation (d : ℕ) (hd : 0<d) :
    ∃ ε : ℚ, ε≠0 ∧ ((perturbedBirkhoff d).map (evalRingHom ε)).det≠0 := by
  let P := (perturbedBirkhoff d).det
  have hP : P≠0 := by
    intro h
    have hz := congrArg (evalRingHom (0:ℚ)) h
    rw [map_zero] at hz
    change (evalRingHom (0:ℚ)) (perturbedBirkhoff d).det=0 at hz
    rw [RingHom.map_det] at hz
    change ((perturbedBirkhoff d).map (evalRingHom 0)).det=0 at hz
    rw [perturbedBirkhoff_eval_zero] at hz
    exact birkhoffMatrix_det_ne_zero d hd hz
  obtain ⟨ε,hε⟩ := Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
  refine ⟨ε,fun hz=>hε (by simp [hz]),?_⟩
  intro he
  have hz : P.eval ε=0 := by
    change evalRingHom ε (perturbedBirkhoff d).det=0
    rw [RingHom.map_det]
    exact he
  exact hε (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz)))

theorem perturbedBirkhoff_eval_mul (d : ℕ) (ε : ℚ)
    (a m : Fin (triangularWidth d)) :
    let ji := (triangularIndexEquiv d).symm a
    ε^ji.2.val*((perturbedBirkhoff d) a m).eval ε =
      ∑ l ∈ Finset.range d, ε^l*(rationalCardinal ji.1.val ji.2.val).eval (l:ℚ)*
        ((derivative^[ji.1.val]) (X^m.val)).eval (l:ℚ) := by
  let ji := (triangularIndexEquiv d).symm a
  have hi : ji.2.val≤ji.1.val := by have := ji.2.isLt; omega
  change ε^ji.2.val*(∑ l ∈ Finset.range d,
     C ((rationalCardinal ji.1.val ji.2.val).eval (l:ℚ)*
        ((derivative^[ji.1.val]) (X^m.val)).eval (l:ℚ)) * X^(l-ji.2.val)).eval ε=_
  rw [eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  by_cases hl : ji.2.val≤l
  · change ε^ji.2.val*(_*_*ε^(l-ji.2.val))=ε^l*_*_
    have hp : ε^l=ε^ji.2.val*ε^(l-ji.2.val) := by
      rw [←pow_add,show ji.2.val+(l-ji.2.val)=l by omega]
    rw [hp]
    ring
  · change ε^ji.2.val*(_*_*ε^(l-ji.2.val))=ε^l*_*_
    have hz : (rationalCardinal ji.1.val ji.2.val).eval (l:ℚ)=0 :=
      rationalCardinal_other (by omega) (by omega)
    rw [hz]
    simp

/-- The lower-order differential coefficients are assembled from the
normalized cardinal columns. -/
def rationalLower (d : ℕ) (ε : ℚ) (α : Fin (triangularWidth d)→ℚ)
    (j : ℕ) : ℚ[X] :=
  ∑ a : Fin (triangularWidth d),
    let ji := (triangularIndexEquiv d).symm a
    if j=ji.1.val then C (α a/ε^ji.2.val)*rationalCardinal j ji.2.val else 0

theorem rationalLower_degree (d : ℕ) (ε : ℚ) (α : Fin (triangularWidth d)→ℚ) (j : ℕ) :
    (rationalLower d ε α j).natDegree≤j := by
  unfold rationalLower
  apply natDegree_sum_le_of_forall_le
  intro a _
  let ji := (triangularIndexEquiv d).symm a
  by_cases h : j=ji.1.val
  · simp only [ji] at h
    rw [ite_eq_left h]
    apply (natDegree_C_mul_le _ _).trans
    exact (rationalCardinal_degree (by rw [h]; have := ji.2.isLt; omega)).le
  · simp only [ji] at h
    rw [ite_eq_right h,natDegree_zero]
    exact Nat.zero_le _

theorem rationalLower_eval (d : ℕ) (ε : ℚ) (hε : ε≠0)
    (α : Fin (triangularWidth d)→ℚ) (m : Fin (triangularWidth d)) :
    (∑ l ∈ Finset.range d, ε^l*(∑ j ∈ Finset.range d,
      (rationalLower d ε α j).eval (l:ℚ)*((derivative^[j]) (X^m.val)).eval (l:ℚ))) =
      ∑ a : Fin (triangularWidth d), α a*((perturbedBirkhoff d) a m).eval ε := by
  simp only [rationalLower,eval_finsetSum,Finset.sum_mul,Finset.mul_sum]
  have swap (l : ℕ) :
    (∑ j ∈ Finset.range d,∑ a : Fin (triangularWidth d),
      ε^l*(if j=((triangularIndexEquiv d).symm a).1.val then
        C (α a/ε^((triangularIndexEquiv d).symm a).2.val)*
          rationalCardinal j ((triangularIndexEquiv d).symm a).2.val else 0).eval (l:ℚ)*
      ((derivative^[j]) (X^m.val)).eval (l:ℚ)) =
    (∑ a : Fin (triangularWidth d),∑ j ∈ Finset.range d,
      ε^l*(if j=((triangularIndexEquiv d).symm a).1.val then
        C (α a/ε^((triangularIndexEquiv d).symm a).2.val)*
          rationalCardinal j ((triangularIndexEquiv d).symm a).2.val else 0).eval (l:ℚ)*
      ((derivative^[j]) (X^m.val)).eval (l:ℚ)) := Finset.sum_comm
  simp only [←mul_assoc]
  simp_rw [swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let ji := (triangularIndexEquiv d).symm a
  have hj : ji.1.val<d := ji.1.isLt
  change (∑ l ∈ Finset.range d,∑ j ∈ Finset.range d,
    ε^l*(if j=ji.1.val then C (α a/ε^ji.2.val)*rationalCardinal j ji.2.val else 0).eval (l:ℚ)*
      ((derivative^[j]) (X^m.val)).eval (l:ℚ))=_
  have hl (l : ℕ) : (∑ j ∈ Finset.range d,
    ε^l*(if j=ji.1.val then C (α a/ε^ji.2.val)*rationalCardinal j ji.2.val else 0).eval (l:ℚ)*
      ((derivative^[j]) (X^m.val)).eval (l:ℚ)) =
    (α a/ε^ji.2.val)*(ε^l*(rationalCardinal ji.1.val ji.2.val).eval (l:ℚ)*
      ((derivative^[ji.1.val]) (X^m.val)).eval (l:ℚ)) := by
    rw [Finset.sum_eq_single ji.1.val]
    · simp; ring
    · intro j _ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_range.mpr hj)).elim
  simp_rw [hl]
  rw [←Finset.mul_sum,←perturbedBirkhoff_eval_mul d ε a m]
  field_simp
  rfl

/-- The weighted polynomial differential functional, linear in its input. -/
def weightedDifferentialEval (d : ℕ) (ε : ℚ) (F : ℕ→ℚ[X]) : ℚ[X] →ₗ[ℚ] ℚ :=
  ∑ l ∈ Finset.range d, ε^l • (Polynomial.leval (l:ℚ)).comp
    (∑ j ∈ Finset.range (d+1),
      (LinearMap.mulLeft ℚ (F j)).comp ((derivative : Module.End ℚ ℚ[X])^j))

theorem weightedDifferentialEval_apply (d : ℕ) (ε : ℚ) (F : ℕ→ℚ[X]) (G : ℚ[X]) :
    weightedDifferentialEval d ε F G =
      ∑ l ∈ Finset.range d, ε^l*(differentialApply d F G).eval (l:ℚ) := by
  simp [weightedDifferentialEval,differentialApply,LinearMap.sum_apply,
    Module.End.pow_apply,smul_eq_mul,eval_finsetSum,eval_mul]

/-- A single nonzero rational geometric parameter gives arbitrary monic
feedback polynomials. The lower differential coefficients are solved in the
same nonsingular matrix for every desired leading coefficient polynomial. -/
theorem exists_rational_annihilator_family (d : ℕ) (hd : 0<d) :
    ∃ ε : ℚ, ε≠0 ∧
      ∀ U : ℚ[X], U.natDegree≤d → ∃ F : ℕ→ℚ[X],
        F d=U ∧ (∀ j≤d,(F j).natDegree≤j) ∧
        ∀ G : ℚ[X], G.natDegree<triangularWidth d →
          weightedDifferentialEval d ε F G=0 := by
  obtain ⟨ε,hε,hM⟩ := exists_rational_perturbation d hd
  refine ⟨ε,hε,fun U hU=>?_⟩
  let M := (perturbedBirkhoff d).map (evalRingHom ε)
  let b : Fin (triangularWidth d)→ℚ := fun m=>
    -(∑ l ∈ Finset.range d, ε^l*U.eval (l:ℚ)*((derivative^[d]) (X^m.val)).eval (l:ℚ))
  let α := Mᵀ⁻¹ *ᵥ b
  have hunit : IsUnit Mᵀ.det := isUnit_iff_ne_zero.mpr (by rw [det_transpose]; exact hM)
  have hα : Mᵀ *ᵥ α=b := by
    rw [show α=Mᵀ⁻¹*ᵥb from rfl,mulVec_mulVec,mul_nonsing_inv _ hunit,one_mulVec]
  let F : ℕ→ℚ[X] := fun j=>if j=d then U else rationalLower d ε α j
  refine ⟨F,by simp [F],?_,?_⟩
  · intro j hj
    by_cases h : j=d
    · simpa [F,h] using hU
    · simpa [F,h] using rationalLower_degree d ε α j
  · have hmon (m : Fin (triangularWidth d)) :
        weightedDifferentialEval d ε F (X^m.val)=0 := by
      rw [weightedDifferentialEval_apply]
      have he (l : ℕ) :
          (differentialApply d F (X^m.val)).eval (l:ℚ) =
            (∑ j ∈ Finset.range d,
              (rationalLower d ε α j).eval (l:ℚ)*((derivative^[j]) (X^m.val)).eval (l:ℚ))+
              U.eval (l:ℚ)*((derivative^[d]) (X^m.val)).eval (l:ℚ) := by
        rw [differentialApply,Finset.sum_range_succ,eval_add,eval_mul,eval_finsetSum]
        simp only [eval_mul,F,if_pos rfl]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j<d := Finset.mem_range.mp hj
        simp [hj'.ne]
      simp_rw [he,mul_add,Finset.sum_add_distrib]
      rw [rationalLower_eval d ε hε α m]
      have h := congrFun hα m
      change (∑ a : Fin (triangularWidth d), ((perturbedBirkhoff d) a m).eval ε*α a)=b m at h
      simp only [mul_comm _ (α _)] at h
      rw [h]
      simp [b,←mul_assoc]
    intro G hG
    let T := weightedDifferentialEval d ε F
    change T G=0
    rw [G.as_sum_range' (triangularWidth d) hG,map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have hm' : m<triangularWidth d := Finset.mem_range.mp hm
    rw [←C_mul_X_pow_eq_monomial,←smul_eq_C_mul,map_smul]
    exact smul_eq_zero_of_right _ (hmon ⟨m,hm'⟩)

/-- A fully rational local circuit of the half-density budget. -/
theorem exists_rational_weighted_circuit {d W N n : ℕ} (hd : 0<d)
    (budget : N+W≤triangularWidth d+d+1) (window : W=n+2*d) :
    ∃ clock : Coord W d→ℚ, Function.Injective clock ∧
      ∃ B : Matrix (Coord W d) (Coord W d) ℚ, (∀ i j,i≤j→B i j=0) ∧
        ∃ E : ℚ[X] →ₗ[ℚ] (Coord W d→ℚ), ∃ D : (Coord W d→ℚ)→ₗ[ℚ] ℚ[X],
          ∀ G : ℚ[X],G.natDegree<N → ∀ bs : List Bool,bs.length≤n →
            D (matrixWord (diagonal clock) B bs (E G))=
              modelWord primitive (fun P=>Polynomial.X*P) bs G := by
  obtain ⟨ε,hε,hfamily⟩ := exists_rational_annihilator_family d hd
  let S : Finset ℚ := (Finset.range d).image (fun l : ℕ=>(l:ℚ))
  let w : ℚ→ℚ := fun x=>∑ l ∈ Finset.range d, if x=(l:ℚ) then ε^l else 0
  have hS : S.card=d := by simp [S,Finset.card_image_of_injective _ Nat.cast_injective]
  have hwEval (l : ℕ) (hl : l<d) : w (l:ℚ)=ε^l := by
    unfold w
    rw [Finset.sum_eq_single l]
    · simp
    · intro j hj hne
      simp [show (l:ℚ)≠(j:ℚ) from fun h=>hne (Nat.cast_injective h).symm]
    · intro hn
      exact (hn (Finset.mem_range.mpr hl)).elim
  have hw : ∀ x∈S,w x≠0 := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    rw [hwEval l (Finset.mem_range.mp hl)]
    exact pow_ne_zero _ hε
  let U (t : ℕ) : ℚ[X] := ∏ j ∈ Finset.range d, (X-C ((t*d+j+1:ℕ):ℚ))
  have hUmonic (t : ℕ) : (U t).Monic := monic_prod_X_sub_C _ _
  have hUd (t : ℕ) : (U t).natDegree=d := by
    unfold U
    rw [natDegree_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rfl
  choose F hF hdF hzero using fun t=>hfamily (U t) (hUd t).le
  have hmonic (t : ℕ) : (F t d).coeff d=1 := by
    rw [hF t,←hUd t]
    exact (hUmonic t).coeff_natDegree
  have hann (t : ℕ) (G : ℚ[X]) (hG : G.natDegree<triangularWidth d) :
      ∑ x∈S,w x*(differentialApply d (F t) G).eval x=0 := by
    have h := hzero t G hG
    rw [weightedDifferentialEval_apply] at h
    unfold S
    rw [Finset.sum_image Nat.cast_injective.injOn]
    rw [←h]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hwEval l (Finset.mem_range.mp hl)]
  let x (t : Fin W) (j : Fin d) : ℚ := ((t.val*d+j.val+1:ℕ):ℚ)
  have hdistinct : Function.Injective (clocks x) := by
    intro i j hij
    have hh : (ofLex i).1.val*d+(ofLex i).2.val+1 =
        (ofLex j).1.val*d+(ofLex j).2.val+1 := Nat.cast_injective (R:=ℚ) hij
    apply (DenseLift.coordFin W d).injective
    apply Fin.ext
    change (ofLex i).2.val+d*(ofLex i).1.val=(ofLex j).2.val+d*(ofLex j).1.val
    rw [mul_comm d (ofLex i).1.val,mul_comm d (ofLex j).1.val]
    omega
  have hsplit (t : Fin W) (j : Fin d) : (F t.val d).eval (x t j)=0 := by
    rw [hF t.val]
    unfold U x
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt)
    simp
  have hdegree : N+n≤d*(d+1) := by
    unfold triangularWidth at budget
    omega
  exact ⟨clocks x,hdistinct,exists_weighted_physical_circuit S hS w hw F hdF hann hmonic
    budget window hdegree x hdistinct hsplit⟩

end
end RKResearch.Certified.Graded.SquareCircuit
