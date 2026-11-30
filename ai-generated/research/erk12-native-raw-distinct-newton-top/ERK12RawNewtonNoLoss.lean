module
public import ERK12RawNewtonLossMoments
public import RKCert.ReviewedNative.WeightedClockBand
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive Polynomial
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 6) (Fin 6) K} {b y h v : Fin 6→K}

/-- A zero-end row has exactly one possible contributing donor
at the second penultimate strict reverse ordinal. -/
theorem raw_transpose_3_of_zero_end (strict : ∀ i j,i ≤ j→A i j=0)
    (w : Fin 6→K) (endZero : w 5=0) :
    mat A.transpose w 3=A 4 3*w 4 := by
  change (∑ i,A i (3:Fin 6)*w i)=A 4 3*w 4
  rw [Finset.sum_eq_single (4:Fin 6)]
  · intro i _ noFour
    by_cases before : i ≤ (3:Fin 6)
    · rw [strict i 3 before,zero_mul]
    · have e : i=(5:Fin 6) := by
        apply Fin.ext
        change i.val=5
        have ne : i.val≠4 := fun eq=>noFour (Fin.ext eq)
        have neq : ¬i.val ≤ 3 := before
        have lt := i.isLt
        omega
      rw [e,endZero,mul_zero]
  · simp

/-- A lost exterior successor must supply a second root of the
actual nonzero affine h-advance multiplier. No quadratic or
cubic multiplier leading coefficient enters this argument. -/
theorem raw_newton_second_quadratic_false
    (strict : ∀ i j,i ≤ j→A i j=0)
    (endY : y 5=0) (endH : h 5=0) (penB : b 4≠0) (penY : y 4≠0)
    (otherH : h 3≠0) (distinct : y 3≠y 4)
    (bLaw : (2:K) • mat A.transpose (fun i=>y i*b i)=(fun i=>y i^2*b i)+h)
    (L : K[X]) (degree : L.degree<(2:WithBot ℕ)) (nonzero : L≠0)
    (hLaw : mat A.transpose h=fun i=>L.eval (y i)*h i)
    (penRoot : L.eval (y 4)=0) (otherQuadratic : h 3=-(b 3*y 3^2)) : False := by
  let w : Fin 6→K := fun i=>y i*b i
  have w5 : w 5=0 := by simp [w,endY]
  have w4 : w 4≠0 := mul_ne_zero penY penB
  have B := congrFun bLaw (3:Fin 6)
  change (2:K)*(mat A.transpose w) 3=y 3^2*b 3+h 3 at B
  rw [raw_transpose_3_of_zero_end strict w w5,otherQuadratic,mul_comm (y 3^2) (b 3),
    add_neg_cancel] at B
  have edge := (mul_eq_zero.mp ((mul_eq_zero.mp B).resolve_left (by norm_num))).resolve_right w4
  have H := congrFun hLaw (3:Fin 6)
  change mat A.transpose h 3=L.eval (y 3)*h 3 at H
  rw [raw_transpose_3_of_zero_end strict h endH,edge,zero_mul] at H
  have root : L.eval (y 3)=0 := (mul_eq_zero.mp H.symm).resolve_right otherH
  apply nonzero
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ({y 3,y 4}:Finset K)
  · simpa [Finset.card_pair distinct] using degree
  · intro a ha
    rcases Finset.mem_insert.mp ha with eq|eq
    · rwa [eq]
    · have e := Finset.mem_singleton.mp eq
      rwa [e]

/-- Total positive top visibility under the one genuine affine
pivot and paid moment laws. It constructs no new rooted tableau; the
six-slot advance, diagonal and adjoint rows are supplied explicitly. -/
theorem raw_distinct_newton_top_visible
    (strict : ∀ i j,i ≤ j→A i j=0)
    (active : ∀ i : Fin 6,i.val<5 → h i≠0)
    (different : ∀ i j : Fin 6,i.val<5 → j.val<5 → y i=y j → i=j)
    (ht : h 5=0) (yt : y 5=0)
    (pB : b 4≠0) (pY : y 4≠0) (pH : h 4=-(b 4*y 4^2))
    (lastB : b 5≠0) (edgeT : A 5 4≠0)
    (bLaw : (2:K) • mat A.transpose (fun i=>y i*b i)=(fun i=>y i^2*b i)+h)
    (L : K[X]) (degree : L.degree<(2:WithBot ℕ)) (nonzero : L≠0)
    (hLaw : mat A.transpose h=fun i=>L.eval (y i)*h i) (penRoot : L.eval (y 4)=0)
    (seen : ∃ i : Fin 6,i.val<5 ∧ v i≠0)
    (hPay : ∀ j k,j+k<4 → clockMoment h y (η A v j) k=0)
    (bPay : ∀ j k,j+k<4 → clockMoment b y (η A v j) (k+2)=
      ((k+2:ℕ):K)*clockMoment b y (η A v (j+1)) (k+1)) :
    tap A b 5 v≠0 := by
  have distinct : y 3≠y 4 := fun eq=>(by decide : (3:Fin 6)≠4)
    (different 3 4 (by decide) (by decide) eq)
  have extLive (j : ℕ) (paid : j ≤ 4) : ∃ i : Fin 6,i.val<5 ∧ η A v j i≠0 := by
    induction j with
    | zero => exact seen
    | succ j ih =>
      by_contra absent
      have extinguished (i : Fin 6) (p : i.val<5) : η A v (j+1) i=0 := by
        by_contra nz
        exact absent ⟨i,p,nz⟩
      have second := raw_first_lost_exterior_forces_second_quadratic strict active different ht yt pH
        j (by omega) (ih (by omega)) extinguished
        (fun k p=>hPay j k (by omega)) (fun k p=>bPay j k (by omega))
      exact raw_newton_second_quadratic_false strict yt ht pB pY (active 3 (by decide)) distinct
        bLaw L degree nonzero hLaw penRoot second
  have base : LateAt 0 v := fun _ impossible=>(Nat.not_lt_zero _ impossible).elim
  have early₄ : LateAt 4 (η A v 4) := base.pow strict 4
  have early₅ : LateAt 5 (η A v 5) := base.pow strict 5
  obtain ⟨i,small,nz⟩ := extLive 4 (by decide)
  have i4 : i=(4:Fin 6) := Fin.ext (by
    change i.val=4
    have lower : 4 ≤ i.val := by by_contra! bad; exact nz (early₄ i bad)
    omega)
  rw [i4] at nz
  have direct : η A v 5 (5:Fin 6)=A 5 4*η A v 4 4 := by
    rw [←eta_step A v 4]
    change (∑ i,A (5:Fin 6) i*η A v 4 i)=_
    rw [Finset.sum_eq_single (4:Fin 6)]
    · intro j _ ne
      by_cases early : j.val<4
      · rw [early₄ j early,mul_zero]
      · have eq : j=(5:Fin 6) := Fin.ext (by
          change j.val=5
          have :=j.isLt
          have n : j.val≠4 := fun e=>ne (Fin.ext e)
          omega)
        rw [eq,strict 5 5 le_rfl,zero_mul]
    · simp
  have paid : tap A b 5 v=b 5*η A v 5 5 := by
    change (∑ i,b i*η A v 5 i)=_
    rw [Finset.sum_eq_single (5:Fin 6)]
    · intro j _ ne
      have lt : j.val<5 := by
        have n : j.val≠5 := fun e=>ne (Fin.ext e)
        have :=j.isLt
        omega
      rw [early₅ j lt,mul_zero]
    · simp
  rw [paid,direct]
  exact mul_ne_zero lastB (mul_ne_zero edgeT nz)

#print axioms raw_transpose_3_of_zero_end
#print axioms raw_newton_second_quadratic_false
#print axioms raw_distinct_newton_top_visible

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
