module

public import RKCert.ReviewedNative.Chronological.DIRKPolynomialContinuationRows
public import RKCert.ReviewedNative.Chronological.DIRKWordSixDependentBranch
public import RKCert.ReviewedNative.Chronological.DIRKWordSixMinor

import RKCert.ReviewedNative.ComplementaryMoments
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open RKResearch Polynomial Module
open scoped BigOperators Polynomial Matrix

variable {K : Type*} [Field K]

private def six_head_minor (s : Fin 6 → K) (t : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i =>
    ![s i.succ.castSucc-t*s i.castSucc.castSucc,
      s i.succ.castSucc/((i.val+2 : ℕ) : K),
      s i.succ.succ/((i.val+3 : ℕ) : K),
      s i.succ.succ/(((i.val+2)*(i.val+3) : ℕ) : K)]

private theorem affine_profile_minor_forces_constant {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 6 ≤ p)
    (s v : Fin 6 → K) (x c t γ δ : K)
    (head : ∀ j, s j = (x-c*((j.val+2 : ℕ) : K))*v j)
    (model : ∀ j : Fin 5, ((j.val+2 : ℕ) : K)*v j.castSucc =
      (γ+δ*((j.val+2 : ℕ) : K))*v j.succ)
    (live : ∀ j : Fin 6, 2 ≤ j.val → v j ≠ 0)
    (key : c*(γ-δ)+δ*x = 1) (dnz : δ ≠ 0) (tnz : t*δ ≠ 1)
    (singular : (six_head_minor s t).det = 0) : c = 0 := by
  by_contra cnz
  let F (a b : K) : K[X] := C a+C b*X
  let L₀ := F x (-c)
  let L₁ := F (x-c) (-c)
  let L₂ := F (x-2*c) (-c)
  let R₀ := F γ δ
  let R₁ := F (γ+δ) δ
  let H := X*L₁-C t*L₀*R₀
  let P : Fin 4 → K[X] := ![H*R₁,L₁*R₁,X*L₂,L₂]
  have oneCap (a b : K) : (F a b).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have oneCoeff (a b : K) : (F a b).coeff 1 = b := by simp [F]
  have mulCap {G H : K[X]} {a b : ℕ} (g : G.natDegree ≤ a) (h : H.natDegree ≤ b) :
      (G*H).natDegree ≤ a+b := natDegree_mul_le.trans (add_le_add g h)
  have L₀cap : L₀.natDegree ≤ 1 := oneCap _ _
  have L₁cap : L₁.natDegree ≤ 1 := oneCap _ _
  have L₂cap : L₂.natDegree ≤ 1 := oneCap _ _
  have R₀cap : R₀.natDegree ≤ 1 := oneCap _ _
  have R₁cap : R₁.natDegree ≤ 1 := oneCap _ _
  have Xcap : (X : K[X]).natDegree ≤ 1 := by simp
  have Hcap : H.natDegree ≤ 2 := (natDegree_sub_le _ _).trans
    (max_le (mulCap Xcap L₁cap) (mulCap ((natDegree_C_mul_le _ _).trans L₀cap) R₀cap))
  have d₁ : (P 1).natDegree ≤ 2 := mulCap L₁cap R₁cap
  have d₂ : (P 2).natDegree ≤ 2 := mulCap Xcap L₂cap
  have d₃ : (P 3).natDegree ≤ 1 := L₂cap
  have cap (j : Fin 4) : (P j).natDegree ≤ 3 := by
    fin_cases j
    · exact mulCap Hcap R₁cap
    · exact d₁.trans (by decide)
    · exact d₂.trans (by decide)
    · exact d₃.trans (by decide)
  have c₀ : (P 0).coeff 3 = c*δ*(t*δ-1) := by
    change (H*R₁).coeff (2+1) = _
    rw [coeff_mul_add_eq_of_natDegree_le Hcap R₁cap,show R₁.coeff 1 = δ from oneCoeff _ _]
    change (X*L₁-C t*L₀*R₀).coeff (1+1)*δ = _
    rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le Xcap L₁cap,
      coeff_mul_add_eq_of_natDegree_le ((natDegree_C_mul_le _ _).trans L₀cap) R₀cap,
      coeff_C_mul,coeff_X_one,show L₀.coeff 1 = -c from oneCoeff _ _,
      show L₁.coeff 1 = -c from oneCoeff _ _,show R₀.coeff 1 = δ from oneCoeff _ _]
    ring
  have c₂ : (P 2).coeff 2 = -c := by
    change (X*L₂).coeff (1+1) = _
    rw [coeff_mul_add_eq_of_natDegree_le Xcap L₂cap,coeff_X_one,one_mul]
    exact oneCoeff _ _
  have c₃ : (P 3).coeff 1 = -c := oneCoeff _ _
  let n (i : Fin 4) : K := ((i.val+2 : ℕ) : K)
  let v₂ (i : Fin 4) := v i.succ.succ
  let M := six_head_minor s t
  have rescale (i j : Fin 4) : n i*(n i+1)*M i j = v₂ i*(P j).eval (n i) := by
    let z := n i
    have zn : z ≠ 0 := units _ (by omega) (by have := i.isLt; omega)
    have zp : z+1 = ((i.val+3 : ℕ) : K) := by simp only [z,n,Nat.cast_add]; ring
    have pn : z+1 ≠ 0 := zp ▸ units _ (by omega) (by have := i.isLt; omega)
    have eq₀ : z*v i.castSucc.castSucc = (γ+δ*z)*v i.succ.castSucc := model i.castSucc
    have eq₁ : (z+1)*v i.succ.castSucc = (γ+δ*(z+1))*v i.succ.succ := by
      rw [zp]
      exact model i.succ
    have va : v i.castSucc.castSucc = (γ+δ*z)*v i.succ.castSucc/z :=
      (eq_div_iff zn).mpr (by simpa [mul_comm] using eq₀)
    have vb : v i.succ.castSucc = (γ+δ*(z+1))*v i.succ.succ/(z+1) :=
      (eq_div_iff pn).mpr (by simpa [mul_comm] using eq₁)
    have sa : s i.castSucc.castSucc = (x-c*z)*v i.castSucc.castSucc := head _
    have sb : s i.succ.castSucc = (x-c*(z+1))*v i.succ.castSucc := by rw [zp]; exact head _
    have sc : s i.succ.succ = (x-c*(z+2))*v i.succ.succ := by
      have sub : z+2 = ((i.succ.succ.val+2 : ℕ) : K) := by
        simp only [z,n,Fin.val_succ,Nat.cast_add,Nat.cast_one]
        ring
      rw [sub]; exact head _
    have den : (((i.val+2)*(i.val+3) : ℕ) : K) = n i*(n i+1) := by rw [Nat.cast_mul,←zp]
    have res₀ : z*(z+1)*M i 0 = v₂ i*(P 0).eval z := by
      change z*(z+1)*(s i.succ.castSucc-t*s i.castSucc.castSucc) = v i.succ.succ*(H*R₁).eval z
      rw [sa,sb,va,vb]
      simp only [H,L₀,L₁,R₀,R₁,F,eval_sub,eval_add,eval_mul,eval_C,eval_X]
      field_simp [zn,pn]
      ring
    have res₁ : z*(z+1)*M i 1 = v₂ i*(P 1).eval z := by
      change z*(z+1)*(s i.succ.castSucc/z) = v i.succ.succ*(L₁*R₁).eval z
      rw [sb,vb]
      simp only [L₁,R₁,F,eval_add,eval_mul,eval_C,eval_X]
      field_simp [zn,pn]
      ring
    have res₂ : z*(z+1)*M i 2 = v₂ i*(P 2).eval z := by
      change z*(z+1)*(s i.succ.succ/((i.val+3 : ℕ) : K)) = v i.succ.succ*(X*L₂).eval z
      rw [sc,←zp]
      simp only [L₂,F,eval_add,eval_mul,eval_C,eval_X]
      field_simp [pn]
      ring
    have res₃ : z*(z+1)*M i 3 = v₂ i*(P 3).eval z := by
      change z*(z+1)*(s i.succ.succ/(((i.val+2)*(i.val+3) : ℕ) : K)) = v i.succ.succ*L₂.eval z
      rw [sc,den]
      change z*(z+1)*(_/(z*(z+1))) = _
      simp only [L₂,F,eval_add,eval_mul,eval_C,eval_X]
      field_simp [zn,pn]
      ring
    fin_cases j <;> assumption
  have independent : LinearIndependent K M.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro a relation
    let Q : K[X] := ∑ j, C (a j)*P j
    have qcap : Q.natDegree ≤ 3 := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_C_mul_le _ _).trans (cap j)
    have nin : Function.Injective n := paid_natCast_injective units (fun i => i.val+2)
      (fun _ _ e => Fin.ext (Nat.add_right_cancel e)) (fun i => by have := i.isLt; omega)
    have qz : Q = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q nin _ (by rw [Fintype.card_fin]; omega)
      intro i
      have e : (∑ j, a j*M i j) = 0 := by
        simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Matrix.col,Matrix.transpose_apply]
          using congrFun relation i
      have get : v₂ i*Q.eval (n i) = (n i*(n i+1))*(∑ j, a j*M i j) := by
        simp only [Q,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_left_comm,←rescale]
        ring
      rw [e,mul_zero] at get
      exact (mul_eq_zero.mp get).resolve_left (live _ (by simp))
    have expand : C (a 0)*P 0+C (a 1)*P 1+C (a 2)*P 2+C (a 3)*P 3 = 0 := by
      simpa only [Q,Fin.sum_univ_four,add_assoc] using qz
    have a₀ : a 0 = 0 := by
      have eq := congrArg (fun q : K[X] => q.coeff 3) expand
      simp only [coeff_add,coeff_C_mul,coeff_zero,c₀,
        coeff_eq_zero_of_natDegree_lt (d₁.trans_lt (by decide : 2<3)),
        coeff_eq_zero_of_natDegree_lt (d₂.trans_lt (by decide : 2<3)),
        coeff_eq_zero_of_natDegree_lt (d₃.trans_lt (by decide : 1<3)),mul_zero,add_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_right (mul_ne_zero (mul_ne_zero cnz dnz) (sub_ne_zero.mpr tnz))
    rw [a₀,map_zero,zero_mul,zero_add] at expand
    let k := x/c-2
    have xdiv : c*(x/c) = x := mul_comm _ _ |>.trans (div_mul_cancel₀ _ cnz)
    have l₂z : L₂.eval k = 0 := by simp only [L₂,F,k,eval_add,eval_mul,eval_C,eval_X]; linear_combination -xdiv
    have l₁c : L₁.eval k = c := by simp only [L₁,F,k,eval_add,eval_mul,eval_C,eval_X]; linear_combination -xdiv
    have evalOne : (P 1).eval k = 1 := by
      change (L₁*R₁).eval k = _
      rw [eval_mul,l₁c]; simp only [R₁,F,eval_add,eval_mul,eval_C,eval_X,k]
      have aux : c*δ*(x/c) = δ*x := by rw [mul_comm c δ,mul_assoc,xdiv]
      linear_combination key+aux
    have a₁ : a 1 = 0 := by
      have ev := congrArg (eval k) expand
      have z₂ : (P 2).eval k = 0 := by change (X*L₂).eval k = 0; rw [eval_mul,l₂z,mul_zero]
      simpa only [eval_add,eval_mul,eval_C,eval_zero,evalOne,z₂,show (P 3).eval k = 0 from l₂z,
        mul_one,mul_zero,add_zero] using ev
    rw [a₁,map_zero,zero_mul,zero_add] at expand
    have a₂ : a 2 = 0 := by
      have e := congrArg (fun q : K[X] => q.coeff 2) expand
      simp only [coeff_add,coeff_C_mul,coeff_zero,c₂,
        coeff_eq_zero_of_natDegree_lt (d₃.trans_lt (by decide : 1<2)),mul_zero,add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (neg_ne_zero.mpr cnz)
    rw [a₂,map_zero,zero_mul,zero_add] at expand
    have a₃ : a 3 = 0 := by
      have e := congrArg (fun q : K[X] => q.coeff 1) expand
      simp only [coeff_C_mul,coeff_zero,c₃] at e
      exact (mul_eq_zero.mp e).resolve_right (neg_ne_zero.mpr cnz)
    intro j
    fin_cases j <;> assumption
  let L := Fintype.linearCombination K M.col
  have surj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp (linearIndependent_iff_injective_fintypeLinearCombination.mp independent)
  choose v hv using fun j : Fin 4 => surj (Pi.single j (1 : K))
  let I : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => v j i
  have invert : M*I = 1 := by
    ext i j
    have e := congrFun (hv j) i
    change (∑ l, v j l • M.col l) i = (Pi.single j (1 : K) : Fin 4 → K) i at e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.col,Matrix.transpose_apply,Matrix.mul_apply,I,Matrix.of_apply,Matrix.one_apply,
      Pi.single_apply,mul_comm] using e
  have e := congrArg Matrix.det invert
  rw [Matrix.det_mul,Matrix.det_one,show M.det = 0 from singular,zero_mul] at e
  exact zero_ne_one e


/-- The anchor and five clock links put every zero-clock row in a
single line. This includes the case where both labels are later
than the first retained row. -/
private theorem unique_zero_clock_six {s : ℕ} (A : Matrix (Fin (s+1)) (Fin (s+1)) K)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1)
    (C : WeakRowCompression (d:=5)
      (fun j => normalize (acWordZeroSpace A 6) (nodes A ^ (j.val+1)))
      ((normalize (acWordZeroSpace A 6)).comp (mat A))) :
    ∀ i j, nodes A (C.label i) = 0 → nodes A (C.label j) = 0 → i = j := by
  let U := acWordZeroSpace A 6
  let V := acWordZeroSpace A 7
  let Z := LinearMap.mulLeft K (nodes A)
  let restrict : Stages K (s+1) →ₗ[K] Stages K 6 :=
    LinearMap.pi fun i => LinearMap.proj (C.label i)
  let W₀ := V.map (normalize U)
  let W := W₀.map restrict
  have small : finrank K W ≤ 1 := by
    have le : finrank K W ≤ finrank K W₀ := Submodule.finrank_map_le _ _
    have he : finrank K W₀ + finrank K U = finrank K V :=
      finrank_map_normalize_add (acWordZeroSpace_mono A (by decide))
    change finrank K V ≤ finrank K U+1 at cap
    omega
  obtain ⟨u,line⟩ := line_of_finrank_le_one small
  let E (j : Fin 6) := normalize U (nodes A ^ (j.val+1))
  have col (j : Fin 6) : restrict (E j-Z (normalize U (nodes A ^ j.val))) ∈ W := by
    have step : nodes A ^ (j.val+1)-Z (nodes A ^ j.val) ∈ V := by
      rw [show Z (nodes A ^ j.val) = nodes A ^ (j.val+1) from (pow_succ' _ _).symm,sub_self]
      exact V.zero_mem
    have z := normalize_transport (diag_acWordZeroSpace A 6) step
    rw [normalize_on_diag] at z
    exact Submodule.mem_map_of_mem z
  choose w hw using fun j => line _ (col j)
  have row (i : Fin 6) (zero : nodes A (C.label i) = 0) (j : Fin 6) :
      E j (C.label i) = u i*w j := by
    have e := congrFun (hw j) i
    change E j (C.label i)-nodes A (C.label i)*normalize U (nodes A ^ j.val) (C.label i) = w j*u i at e
    simpa only [zero,zero_mul,sub_zero,mul_comm (w j)] using e
  intro i j zi zj
  by_contra hij
  have un : u j ≠ 0 := by
    intro z
    apply C.independent.ne_zero j
    funext k
    change E k (C.label j) = 0
    rw [row j zj k,z,zero_mul]
  have prop : (fun k => E k (C.label i)) = (u i/u j) • (fun k => E k (C.label j)) := by
    funext k
    change E k (C.label i) = (u i/u j)*E k (C.label j)
    rw [row i zi,row j zj,←mul_assoc,div_mul_cancel₀ _ un]
  apply (linearIndependent_iff_notMem_span.mp C.independent) i
  change (fun k => E k (C.label i)) ∈ _
  rw [prop]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,⟨Set.mem_univ _,Ne.symm hij⟩,rfl⟩)

private theorem sum_first_six {m : ℕ} (hm : m ≤ 6) (f : Fin 6 → K)
    (tail : ∀ j : Fin 6, m ≤ j.val → f j = 0) :
    (∑ j,f j) = ∑ j : Fin m, f ⟨j.val,j.isLt.trans_le hm⟩ := by
  let g (j : ℕ) := if h : j<6 then f ⟨j,h⟩ else 0
  calc
    _ = ∑ j ∈ Finset.range 6,g j := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [g]
    _ = ∑ j ∈ Finset.range m,g j := by
      symm
      apply Finset.sum_subset (Finset.range_mono hm)
      intro j hj hj'
      have h := Finset.mem_range.mp hj
      have z := tail ⟨j,h⟩ (le_of_not_gt (fun lt => hj' (Finset.mem_range.mpr lt)))
      simpa [g,h] using z
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp [g,j.isLt.trans_le hm]

private theorem independent_affine_model {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 7 ≤ p)
    (s z : Fin 6 → K) (t b x c e : K) (kap : x*e+t*b*c ≠ 0)
    (affine : ∀ j : Fin 6, (x-((j.val+2 : ℕ) : K)*c)*z j = (t*b+((j.val+2 : ℕ) : K)*e)*s j)
    (clock : ∀ j : Fin 5, z j.succ = x*z j.castSucc+b*(s j.succ-t*s j.castSucc))
    (noThree : ∀ j : Fin 4, ¬
      (s j.castSucc.castSucc = 0 ∧ s j.succ.castSucc = 0 ∧ s j.succ.succ = 0)) :
    let δ := (e+b*c)/(x*e+t*b*c)
    let γ := δ+b*(t-x)/(x*e+t*b*c)
    ∃ v : Fin 6 → K,
      (∀ j, s j = (x-c*((j.val+2 : ℕ) : K))*v j) ∧
      (∀ j, z j = (t*b+e*((j.val+2 : ℕ) : K))*v j) ∧
      (∀ j : Fin 5, ((j.val+2 : ℕ) : K)*v j.castSucc = (γ+δ*((j.val+2 : ℕ) : K))*v j.succ) ∧
      (∀ j : Fin 6, 2 ≤ j.val → v j ≠ 0) ∧ c*(γ-δ)+δ*x = 1 := by
  let κ := x*e+t*b*c
  let δ := (e+b*c)/κ
  let γ := δ+b*(t-x)/κ
  let v (j : Fin 6) := (e*s j+c*z j)/κ
  let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
  have nk : κ ≠ 0 := kap
  have scaled (j : Fin 6) : v j*κ = e*s j+c*z j := div_mul_cancel₀ _ nk
  have sEq (j : Fin 6) : s j = (x-c*n j)*v j := by
    apply mul_right_cancel₀ nk
    rw [mul_assoc,scaled]
    have h : (x-n j*c)*z j = (t*b+n j*e)*s j := affine j
    dsimp only [κ]
    linear_combination -c*h
  have zEq (j : Fin 6) : z j = (t*b+e*n j)*v j := by
    apply mul_right_cancel₀ nk
    rw [mul_assoc,scaled]
    have h : (x-n j*c)*z j = (t*b+n j*e)*s j := affine j
    dsimp only [κ]
    linear_combination e*h
  have fracδ : δ*κ = e+b*c := div_mul_cancel₀ _ nk
  have fracγ : γ*κ = (e+b*c)+b*(t-x) := by
    dsimp only [γ]
    rw [add_mul,fracδ,div_mul_cancel₀ _ nk]
  have model (j : Fin 5) :
      n j.castSucc * v j.castSucc = (γ+δ*n j.castSucc)*v j.succ := by
    have ea := clock j
    rw [sEq,zEq,zEq,sEq] at ea
    have nn : n j.succ = n j.castSucc+1 := by
      simp only [n,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      ring
    rw [nn] at ea
    apply mul_left_cancel₀ nk
    have comb : κ*(γ+δ*n j.castSucc) =
        (e+b*c)*(n j.castSucc+1)+b*(t-x) := by
      rw [mul_add,mul_comm κ γ,←mul_assoc,mul_comm κ δ,fracγ,fracδ]
      ring
    rw [←mul_assoc,←mul_assoc,comb]
    dsimp only [κ]
    linear_combination -ea
  have back (j : Fin 5) (z : v j.succ = 0) : v j.castSucc = 0 := by
    have q := model j
    rw [z,mul_zero] at q
    exact (mul_eq_zero.mp q).resolve_left (units _ (by omega) (by have := j.isLt; omega))
  refine ⟨v,sEq,zEq,model,?_,?_⟩
  · intro j high hz
    let i : Fin 4 := ⟨j.val-2,by have := j.isLt; omega⟩
    have eq : j = i.succ.succ := Fin.ext (by simp only [Fin.val_succ,i]; omega)
    have z₂ : v i.succ.succ = 0 := eq ▸ hz
    have z₁ : v i.succ.castSucc = 0 := back i.succ z₂
    have z₀ : v i.castSucc.castSucc = 0 := back i.castSucc z₁
    apply noThree i
    simp only [sEq,z₀,z₁,z₂,mul_zero,and_self]
  · change c*(γ-δ)+δ*x=1
    apply mul_right_cancel₀ nk
    rw [add_mul, mul_assoc c,sub_mul,fracγ,fracδ,one_mul,
      mul_right_comm δ x,fracδ]
    dsimp only [κ]
    ring

/-- The six-column chart cannot have both a one-dimensional exit
and a paid singular minor. The two affine cases use the same minor;
the proof does not depend on which rank cap made it singular. -/
private theorem forward_word_six_singular_minor_impossible {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ho : HasACWordOrder p A b) (hp : 7 ≤ p)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    let U := acWordZeroSpace A 6
    let f (j : Fin 6) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) f ((normalize U).comp (mat A)),
      (six_head_minor (fun j => f j (C.label 0)) (nodes A (C.label 0))).det = 0 → False := by
  dsimp only
  intro C singular
  let r (i j : Fin 6) := normalize (acWordZeroSpace A 6) (nodes A ^ (j.val+1)) (C.label i)
  let x (i : Fin 6) := nodes A (C.label i)
  let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
  obtain ⟨u,_,clock,center,guard,noThree,_,nondep⟩ :=
    forward_word_six_dependent_affine_excluded_of_singular_minor ho hp cap C singular
  have clock₅ (i : Fin 6) (j : Fin 5) :
      r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc) := clock i j.castSucc
  have cent (i j : Fin 6) : n j*((∑ l, C.B i l*r l j)-u i*C.B 0 0*r 0 j) =
      x i*r i j-x 0*u i*r 0 j := center i j
  have units (j : ℕ) (pos : 0 < j) (pay : j ≤ p) : (j : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos pay).ne_zero
  let c := C.B 1 1
  let e := C.B 1 0-u 1*C.B 0 0
  let κ := x 1*e+x 0*u 1*c
  let δ := (e+u 1*c)/κ
  let γ := δ+u 1*(x 0-x 1)/κ
  have affine (j : Fin 6) : (x 1-n j*c)*r 1 j = (x 0*u 1+n j*e)*r 0 j := by
    have taps : (∑ l, C.B 1 l*r l j) = C.B 1 0*r 0 j+C.B 1 1*r 1 j := by
      rw [sum_first_six (m:=2) (by decide) _ (fun l hl => by
        rw [C.weak _ _ (by exact hl),zero_mul]), Fin.sum_univ_two]
      rfl
    have he := cent 1 j
    rw [taps] at he
    dsimp only [c,e]
    linear_combination -he
  obtain ⟨v,sModel,zModel,model,live,key⟩ :=
    independent_affine_model units hp (r 0) (r 1) (x 0) (u 1) (x 1) c e nondep affine (clock₅ 1) noThree
  let L : K[X] := Polynomial.C (x 1)-Polynomial.C c*X
  let G : K[X] := Polynomial.C (x 0*u 1)+Polynomial.C e*X
  have Lcap : L.natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have Gcap : G.natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_C]; decide) ((natDegree_C_mul_le _ _).trans (by simp)))
  have first (j : Fin 6) : r 0 j = L.eval (n j)*v j := by
    simpa only [L,eval_sub,eval_mul,eval_C,eval_X] using sModel j
  have second (j : Fin 6) : r 1 j = G.eval (n j)*v j := by
    simpa only [G,eval_add,eval_mul,eval_C,eval_X] using zModel j
  have extend (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2) (P : Fin (q+1) → K[X])
      (base : P 0 = L) (bounds : ∀ j, (P j).natDegree ≤ q)
      (old : ∀ (i : Fin (q+1)) (j : Fin 6),
        r ⟨i.val,by have := i.isLt; omega⟩ j = (P i).eval (n j)*v j)
      (S : Finset (Fin 5)) (size : q+2 < S.card) (nz : ∀ i ∈ S, v i.succ ≠ 0) :
      let i : Fin 6 := ⟨q+1,by omega⟩
      x i*δ = 1 ∧ ∃ Q : K[X], Q.natDegree = q+1 ∧
        (∀ k, r i k = Q.eval (n k)*v k) ∧
        (x 0*δ = 1 ∨ L.degree < (q : WithBot ℕ) → γ/δ = ((q+1 : ℕ) : K)) := by
    dsimp only
    let i : Fin 6 := ⟨q+1,by omega⟩
    let keep (j : Fin (q+2)) : Fin 6 := ⟨j.val,by have := j.isLt; omega⟩
    let rows := r ∘ keep
    have ind : LinearIndependent K rows :=
      C.independent.comp keep (fun j k e => Fin.ext (congrArg (fun l : Fin 6 => l.val) e))
    let tap (j : Fin (q+1)) := C.B i (keep j.castSucc)-if j=0 then u i*C.B 0 0 else 0
    have prev (l : Fin (q+1)) (j : Fin 6) : rows l.castSucc j = (P l).eval (n j)*v j := old l j
    have prim (j : Fin 6) :
        n j*(C.B i i*rows (Fin.last (q+1)) j+∑ l, tap l*rows l.castSucc j) =
          x i*rows (Fin.last (q+1)) j-x 0*u i*rows (0 : Fin (q+1)).castSucc j := by
      have taps := sum_first_six (m:=q+2) (by omega)
        (fun l => C.B i l*r l j) (fun l hl => by
          have lt : i < l := by change q+1 < l.val; omega
          rw [C.weak _ _ lt,zero_mul])
      change (∑ l, C.B i l*r l j) = ∑ l : Fin (q+2), C.B i (keep l)*r (keep l) j at taps
      conv_rhs at taps => rw [Fin.sum_univ_castSucc]
      have adjust : (∑ l, tap l*rows l.castSucc j) =
          (∑ l : Fin (q+1), C.B i (keep l.castSucc)*r (keep l.castSucc) j)-u i*C.B 0 0*r 0 j := by
        simp only [tap,rows,Function.comp_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        rfl
      have he := cent i j
      rw [taps] at he
      change n j*(C.B i i*r i j+∑ l, tap l*rows l.castSucc j) = x i*r i j-x 0*u i*r 0 j
      rw [adjust]
      change n j*((∑ l : Fin (q+1), C.B i (keep l.castSucc)*r (keep l.castSucc) j)+C.B i i*r i j-
        u i*C.B 0 0*r 0 j) = x i*r i j-x 0*u i*r 0 j at he
      linear_combination he
    have hclock (j : Fin 5) :
        rows (Fin.last (q+1)) j.succ = x i*rows (Fin.last (q+1)) j.castSucc+
          u i*(rows (0 : Fin (q+1)).castSucc j.succ-x 0*rows (0 : Fin (q+1)).castSucc j.castSucc) :=
      clock₅ i j
    have zg (yz : x i = 0) : x 0*u i*(P 0).eval 0 ≠ 0 := by
      have ne : i ≠ 0 := fun z => by have h := congrArg (fun k : Fin 6 => k.val) z; change q+1 = 0 at h; omega
      have nonzero : x 0*u i ≠ 0 := guard i ne yz
      have nonzero₂ : x 1 ≠ 0 := by
        intro zz
        have eq := unique_zero_clock_six A cap C (1 : Fin 6) i zz yz
        have h := congrArg (fun k : Fin 6 => k.val) eq
        change 1 = q+1 at h
        omega
      rw [base,show L.eval 0 = x 1 by simp [L]]
      exact mul_ne_zero nonzero nonzero₂
    obtain ⟨_,prod,Q,deg,form,_,ratio⟩ :=
      polynomial_continuation_of_rows (m:=4) units hp v rows ind P bounds tap
        (x i) (C.B i i) (x 0) (u i) γ δ S size nz zg prev prim model hclock
    exact ⟨prod,Q,deg,form,by simpa only [base] using ratio⟩
  let P₁ : Fin 2 → K[X] := Fin.cases L (fun _ => G)
  let S₁ := Finset.univ.erase (0 : Fin 5)
  have b₁ (j : Fin 2) : (P₁ j).natDegree ≤ 1 := by
    fin_cases j
    · exact Lcap
    · exact Gcap
  have a₁ (i : Fin 2) (j : Fin 6) :
      r ⟨i.val,by have := i.isLt; omega⟩ j = (P₁ i).eval (n j)*v j := by
    fin_cases i
    · exact first j
    · exact second j
  have fresh (i : Fin 5) (hi : i ∈ S₁) : v i.succ ≠ 0 := by
    have ne := (Finset.mem_erase.mp hi).1
    have val : i.val ≠ 0 := fun e => ne (Fin.ext e)
    exact live i.succ (by rw [Fin.val_succ]; omega)
  obtain ⟨prod,Q,degree,fit,ratio₁⟩ := extend 1 (by decide) (by decide) P₁ rfl b₁ a₁ S₁ (by decide) fresh
  have dnz : δ ≠ 0 := by
    intro z
    change x 2*δ=1 at prod
    rw [z,mul_zero] at prod
    exact zero_ne_one prod
  have hcase : x 0*δ = 1 ∨ L.degree < (1 : WithBot ℕ) := by
    by_cases tδ : x 0*δ = 1
    · exact Or.inl tδ
    · have cz := affine_profile_minor_forces_constant units (by omega) (r 0) v (x 1) c (x 0) γ δ
        sModel model live key dnz tδ singular
      right
      rw [show L = Polynomial.C (x 1) by simp [L,cz]]
      exact (degree_C_le).trans_lt (by decide)
  have two : γ/δ = 2 := ratio₁ hcase
  have γ₂ : γ = 2*δ := (div_eq_iff dnz).mp two
  have v₂ : v 1 ≠ 0 := by
    intro z
    have he : (3 : K)*v 1 = (γ+δ*3)*v 2 := model 1
    rw [z,mul_zero,γ₂,show (2:K)*δ+δ*3=5*δ by ring] at he
    exact mul_ne_zero (mul_ne_zero (units 5 (by decide) (by omega)) dnz) (live 2 (by decide)) he.symm
  let P₂ : Fin 3 → K[X] := Fin.cases L (Fin.cases G (fun _ => Q))
  have b₂ (j : Fin 3) : (P₂ j).natDegree ≤ 2 := by
    fin_cases j
    · exact Lcap.trans (by decide)
    · exact Gcap.trans (by decide)
    · exact degree.le
  have a₂ (i : Fin 3) (j : Fin 6) :
      r ⟨i.val,by have := i.isLt; omega⟩ j = (P₂ i).eval (n j)*v j := by
    fin_cases i
    · exact first j
    · exact second j
    · exact fit j
  have fresh₂ (i : Fin 5) (_ : i ∈ Finset.univ) : v i.succ ≠ 0 := by
    by_cases z : i = 0
    · subst i; exact v₂
    · exact fresh i (Finset.mem_erase.mpr ⟨z,Finset.mem_univ _⟩)
  obtain ⟨_,_,_,_,ratio₂⟩ := extend 2 (by decide) (by decide) P₂ rfl b₂ a₂ Finset.univ (by decide) fresh₂
  have low : L.degree < (2 : WithBot ℕ) :=
    (degree_le_of_natDegree_le Lcap).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have three : γ/δ = 3 := ratio₂ (Or.inr low)
  apply one_ne_zero (α:=K)
  linear_combination two-three


/-- The shifted Hilbert moments supply the same scan for either
minor payment. No row or coefficient data are reselected on the
two branches of the disjunction. -/
private theorem forward_word_six_paid_caps_impossible {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1)
    (small : finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 4) + 3 ∨
      finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 5) + 1) : False := by
  let U := acWordZeroSpace A 6
  let P (j : Fin 6) := normalize U (nodes A ^ (j.val+1))
  have sep : Function.Injective (Fintype.linearCombination K P) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    let a₀ : Fin 7 → K := Fin.cases 0 a
    have normPow (j : Fin 6) : normTree A (clockTree j.succ.val) = nodes A ^ (j.val+1) := by
      rw [normTree_clockTree]
      rfl
    have hz : normalize U (coeffEval A 6 a₀) = 0 := by
      rw [coeffEval_apply, map_sum, Fin.sum_univ_succ]
      simpa only [map_smul,a₀,Fin.cases_zero,Fin.cases_succ,zero_smul,map_zero,
        zero_add,normPow,← Fintype.linearCombination_apply,P] using ha
    have mem : coeffEval A 6 a₀ ∈ U :=
      (normalize_ker U) ▸ LinearMap.mem_ker.mpr hz
    have units (n : ℕ) (hn : 0 < n) (hpay : n ≤ p) : (n : K) ≠ 0 :=
      (ho.hasQuadratureOrder.isUnit hn hpay).ne_zero
    apply _root_.funext
    apply moments_detect_of_units units (d:=2) (by decide) (by omega)
      (fun i j => by have := i.isLt; have := j.isLt; omega) a
    intro i
    have eq : probe A b i.val (coeffEval A 6 a₀) = 0 :=
      ho.zeroSpace_le_probe_ker (by have := i.isLt; omega) mem
    rw [probe_coeffEval_of_quadrature ho.hasQuadratureOrder (by have := i.isLt; omega),
      Fin.sum_univ_succ] at eq
    simpa only [a₀,Fin.cases_zero,Fin.cases_succ,Fin.val_succ,zero_div,zero_add,
      Nat.add_assoc] using eq
  have causal : WeakCausal (mat A) := by
    intro i v h
    change (A *ᵥ v) i = 0
    rw [lowerTriangular_mulVec_pivot ha i v (fun k hk => h k hk.le),h _ le_rfl,mul_zero]
  obtain ⟨C⟩ := weakRowCompression_exists P _ (normalize_comp_weak U causal) sep
  exact forward_word_six_singular_minor_impossible ho (by omega) cap C
    (forward_word_six_greedy_minor_of_dim_caps ha ho (by omega) small C)
/-- At word order at least twelve, a one-dimensional forward exit
from grade six forces four dimensions since grade four. All six
positive clock inputs are separated by the shifted Hilbert moments,
so this statement needs no compression witness as a hypothesis. -/
theorem forward_word_grade_six_gain_of_small_exit {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    finrank K (acWordZeroSpace A 4) + 4 ≤ finrank K (acWordZeroSpace A 6) := by
  by_contra z
  have small : finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 4)+3 := by omega
  exact forward_word_six_paid_caps_impossible ha ho hp cap (Or.inl small)

/-- A single forward exit at grade seven also forces two new
directions from grade five to grade six. -/
theorem forward_word_grade_six_adjacent_gain_of_small_exit {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    finrank K (acWordZeroSpace A 5) + 2 ≤ finrank K (acWordZeroSpace A 6) := by
  by_contra z
  exact forward_word_six_paid_caps_impossible ha ho hp cap (Or.inr (by omega))

end RKResearch.Certified.Graded.Chronological
