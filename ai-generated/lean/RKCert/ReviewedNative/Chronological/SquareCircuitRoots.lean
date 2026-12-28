module

public import RKCert.ReviewedNative.Chronological.SquareCircuitLocal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

@[expose] public section

/-! Ordered-field part of the local circuit. A polynomial intermediate
value property suffices; neither completeness for arbitrary continuous
functions nor any trigonometric values are used. -/
namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial Polynomial.Chebyshev Matrix
open scoped BigOperators Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Only this algebraic intermediate value property is needed.
It is true in every real closed ordered field. -/
def PolynomialIVT (K : Type*) [Field K] [LinearOrder K] : Prop :=
  ∀ (P : K[X]) (a b : K), a<b → P.eval a*P.eval b<0 →
    ∃ x, a<x ∧ x<b ∧ P.eval x=0

/-- Product of differences at an ordered site, with its exact sign. -/
theorem ordered_diff_sign {n : ℕ} (x : Fin n→K) (mono : StrictMono x) (i : Fin n) :
    0<(-1:K)^(n-1-i.val) * ∏ j ∈ Finset.univ.erase i, (x i-x j) := by
  let sg : Fin n→K := fun j=>if i<j then -1 else 1
  have hs : (∏ j∈Finset.univ.erase i, sg j)=(-1:K)^(n-1-i.val) := by
    unfold sg
    rw [Finset.prod_ite]
    have he : (Finset.univ.erase i).filter (fun j=>i<j)=Finset.Ioi i := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Ioi]
      exact ⟨And.right,fun h=>⟨ne_of_gt h,h⟩⟩
    rw [he,Finset.prod_const,Fin.card_Ioi,Finset.prod_const_one,mul_one]
  rw [←hs,←Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  have hn := (Finset.mem_erase.mp hj).1
  unfold sg
  by_cases h : i<j
  · rw [ite_eq_left h]
    have hh := mono h
    linarith
  · rw [ite_eq_right h,one_mul]
    exact sub_pos.mpr (mono (lt_of_le_of_ne (le_of_not_gt h) hn))

theorem cheb_derivative_sign {n : ℕ} (x : Fin n→K) (mono : StrictMono x)
    (roots : ∀ i,(T K n).eval (x i)=0) (i : Fin n) :
    0<(-1:K)^(n-1-i.val)*(derivative (T K n)).eval (x i) := by
  classical
  let : DecidableEq K := Classical.decEq K
  let S := Finset.univ.image x
  have card : S.card=n := by simp [S,Finset.card_image_of_injective _ mono.injective]
  have rs : ∀ y∈S,(T K n).eval y=0 := by
    intro y hy
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
    exact roots j
  have hx : x i∈S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let c := (T K n).leadingCoeff
  have hc : 0<c := by simp only [c,leadingCoeff_T]; exact pow_pos (by norm_num) _
  have he : (derivative (T K n)).eval (x i) =
      c * ∏ j∈Finset.univ.erase i,(x i-x j) := by
    have hf := cheb_factor S card rs
    conv_lhs => rw [hf,derivative_C_mul,eval_mul,eval_C,sitePolynomial_derivative S hx]
    unfold eraseSite sitePolynomial
    dsimp only [S]
    rw [eval_prod,←Finset.image_erase mono.injective]
    rw [Finset.prod_image mono.injective.injOn]
    simp [c]
  rw [he,←mul_assoc,mul_comm ((-1:K)^(n-1-i.val)) c,mul_assoc]
  exact mul_pos hc (ordered_diff_sign x mono i)

/-- At a root of T_n, the next Chebyshev polynomial has the opposite
sign of the derivative of T_n, since |x|<1. -/
theorem cheb_next_sign {n : ℕ} (x : Fin n→K) (mono : StrictMono x)
    (roots : ∀ i,(T K n).eval (x i)=0)
    (bounds : ∀ i,-1<x i ∧ x i<1) (i : Fin n) :
    0<(-1:K)^(n-i.val)*(T K (n+1:ℕ)).eval (x i) := by
  have hn : 0<(n:K) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have h := congrArg (eval (x i))
    (one_sub_X_sq_mul_derivative_T_eq_poly_in_T (R:=K) ((n:ℤ)-1))
  simp only [show (n:ℤ)-1+1=n by omega,eval_mul,eval_sub,eval_pow,eval_X,eval_one,
    roots i,mul_zero,sub_zero] at h
  have hcast : (↑((n:ℤ)-1):K[X])+1=(n:K[X]) := by push_cast; ring
  rw [hcast,eval_natCast] at h
  have hT := congrArg (eval (x i)) (T_add_one K (n:ℤ))
  simp only [eval_sub,eval_mul,eval_ofNat,eval_X,roots i,mul_zero,zero_sub] at hT
  have he : (T K (n+1:ℕ)).eval (x i)=-(T K ((n:ℤ)-1)).eval (x i) := by
    exact_mod_cast hT
  have hp := cheb_derivative_sign x mono roots i
  have hx : 0<1-(x i)^2 := by
    have h1 : 0<1-x i := sub_pos.mpr (bounds i).2
    have h2 : 0<1+x i := by linarith [(bounds i).1]
    nlinarith [mul_pos h1 h2]
  have hss : n-i.val=n-1-i.val+1 := by omega
  rw [he,hss,pow_succ]
  have hmul : (n:K)*((-1:K)^(n-1-i.val)*(-1)*(-(T K ((n:ℤ)-1)).eval (x i))) =
      (1-(x i)^2)*((-1:K)^(n-1-i.val)*(derivative (T K n)).eval (x i)) := by
    linear_combination -((-1:K)^(n-1-i.val))*h
  have hpos : 0 < (n:K)*((-1:K)^(n-1-i.val)*(-1)*(-(T K ((n:ℤ)-1)).eval (x i))) := by
    rw [hmul]
    exact mul_pos hx hp
  exact pos_of_mul_pos_right hpos hn.le

def chebEdges {n : ℕ} (x : Fin n→K) (j : Fin (n+2)) : K :=
  if h : j.val=0 then -1
  else if h' : j.val=n+1 then 1
  else x ⟨j.val-1,by have := j.isLt; omega⟩

theorem chebEdges_mono {n : ℕ} (x : Fin n→K) (mono : StrictMono x)
    (bounds : ∀ i,-1<x i ∧ x i<1) : StrictMono (chebEdges x) := by
  intro i j hij
  unfold chebEdges
  split
  · split
    · omega
    · split
      · norm_num
      · exact (bounds _).1
  · split
    · have hi := i.isLt
      have hj := j.isLt
      omega
    · split
      · omega
      · split
        · exact (bounds _).2
        · apply mono
          change i.val-1 < j.val-1
          omega

theorem chebEdges_sign {n : ℕ} (x : Fin n→K) (mono : StrictMono x)
    (roots : ∀ i,(T K n).eval (x i)=0) (bounds : ∀ i,-1<x i ∧ x i<1)
    (j : Fin (n+2)) :
    0<(-1:K)^(n+1-j.val)*(T K (n+1:ℕ)).eval (chebEdges x j) := by
  unfold chebEdges
  split
  · rename_i hj
    rw [hj,Nat.sub_zero,T_eval_neg_one,Int.cast_negOnePow_natCast,←mul_pow]
    norm_num
  · split
    · rename_i _ hj
      rw [hj,Nat.sub_self,pow_zero,T_eval_one,one_mul]
      exact zero_lt_one
    · rename_i h0 h1
      let i : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
      have h := cheb_next_sign x mono roots bounds i
      have hE : n+1-j.val=n-i.val := by dsimp [i]; omega
      rw [hE]
      exact h

theorem sign_change_of_alternating (a b : K) (k : ℕ)
    (ha : 0<(-1:K)^(k+1)*a) (hb : 0<(-1:K)^k*b) : a*b<0 := by
  have hp := mul_pos ha hb
  have h : ((-1:K)^(k+1)*a)*((-1:K)^k*b)=-(a*b) := by
    rw [pow_succ]
    calc
      _ = (((-1:K)^k)*((-1:K)^k))*(-(a*b)) := by ring
      _ = _ := by rw [←mul_pow]; norm_num
  rw [h] at hp
  exact neg_pos.mp hp

/-- Distinct roots in the open unit interval for every Chebyshev
polynomial, via successive interlacing and polynomial IVT. -/
theorem exists_cheb_nodes (ivt : PolynomialIVT K) (n : ℕ) :
    ∃ x : Fin n→K, StrictMono x ∧ (∀ i,(T K n).eval (x i)=0) ∧
      ∀ i,-1<x i ∧ x i<1 := by
  induction n with
  | zero => exact ⟨fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
  | succ n ih =>
    obtain ⟨x,mono,roots,bounds⟩:=ih
    let a := chebEdges x
    have am : StrictMono a := chebEdges_mono x mono bounds
    have ex (i : Fin (n+1)) : ∃ z, a i.castSucc<z ∧ z<a i.succ ∧
        (T K (n+1:ℕ)).eval z=0 := by
      apply ivt
      · exact am (Fin.castSucc_lt_succ)
      · have h0 := chebEdges_sign x mono roots bounds i.castSucc
        have h1 := chebEdges_sign x mono roots bounds i.succ
        change 0<(-1:K)^(n+1-i.val)*(T K (n+1:ℕ)).eval (a i.castSucc) at h0
        change 0<(-1:K)^(n+1-(i.val+1))*(T K (n+1:ℕ)).eval (a i.succ) at h1
        rw [show n+1-i.val=n-i.val+1 by have :=i.isLt; omega] at h0
        rw [show n+1-(i.val+1)=n-i.val by omega] at h1
        exact sign_change_of_alternating _ _ _ h0 h1
    choose z hz0 hz1 hz2 using ex
    refine ⟨z,?_,hz2,?_⟩
    · intro i j hij
      have hle : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
      exact (hz1 i).trans_le (am.monotone hle) |>.trans (hz0 j)
    · intro i
      have hL : a (0:Fin (n+2))=-1 := by simp [a,chebEdges]
      have hR : a (Fin.last (n+1))=1 := by simp [a,chebEdges]
      have hL' := am.monotone (show (0:Fin (n+2)) ≤ i.castSucc from Fin.zero_le _)
      have hR' := am.monotone (Fin.le_last i.succ)
      rw [hL] at hL'
      rw [hR] at hR'
      exact ⟨hL'.trans_lt (hz0 i),(hz1 i).trans_le hR'⟩

theorem exists_cheb_site_set (ivt : PolynomialIVT K) (d : ℕ) (even : 2∣d) :
    ∃ S : Finset K, S.card=d ∧ (∀ x∈S,(T K d).eval x=0) ∧
      (∀ x∈S,-1<x ∧ x<1 ∧ x≠0) := by
  obtain ⟨x,mono,roots,bounds⟩:=exists_cheb_nodes ivt d
  refine ⟨Finset.univ.image x,by simp [Finset.card_image_of_injective _ mono.injective],?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
    exact roots i
  · intro y hy
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
    refine ⟨(bounds i).1,(bounds i).2,?_⟩
    intro h
    have hz := roots i
    have hev : Even (d:ℤ) := by obtain ⟨m,hm⟩:=even; exact ⟨m,by omega⟩
    rw [h,T_eval_zero_of_even (R:=K) hev] at hz
    exact (by simpa [Int.cast_negOnePow_natCast] using hz : (-1:K)^(d/2) = 0) |> (pow_ne_zero _ (by norm_num)).elim

/-- A single strictly positive bound for finitely many positive
quantities; no Archimedean assumption is needed. -/
theorem finite_positive_bound {I : Type*} [Fintype I] (f : I→K)
    (pos : ∀ i,0<f i) : ∃ a : K,0<a ∧ ∀ i,a<f i := by
  classical
  have h (S : Finset I) : ∃ a : K,0<a ∧ ∀ i∈S,a<f i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert i S hi ih =>
      obtain ⟨a,ha,hS⟩:=ih
      refine ⟨min a (f i/2),lt_min ha (by linarith [pos i]),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (min_le_right _ _).trans_lt (by linarith [pos j])
      · exact (min_le_left _ _).trans_lt (hS j hj)
  obtain ⟨a,ha,hS⟩:=h Finset.univ
  exact ⟨a,ha,fun i=>hS i (Finset.mem_univ _)⟩

/-- Choose disjoint small intervals around nonzero interior sites. -/
theorem site_radius {d : ℕ} (x : Fin d→K) (inj : Function.Injective x)
    (bounds : ∀ i,-1<x i ∧ x i<1 ∧ x i≠0) :
    ∃ r : K, 0<r ∧ (∀ i,r<abs (x i) ∧ r<1-abs (x i)) ∧
      ∀ i j, i≠j→2*r<abs (x i-x j) := by
  let f (i : Fin d) := min (abs (x i)) (1-abs (x i))
  have hf (i : Fin d) : 0<f i := by
    apply lt_min
    · exact abs_pos.mpr (bounds i).2.2
    · have h := abs_lt.mpr ⟨(bounds i).1,(bounds i).2.1⟩
      exact sub_pos.mpr h
  let g (ij : Fin d×Fin d) := if ij.1=ij.2 then 1 else abs (x ij.1-x ij.2)/2
  have hg (ij : Fin d×Fin d) : 0<g ij := by
    unfold g
    split
    · exact zero_lt_one
    · rename_i h
      have h' : 0<abs (x ij.1-x ij.2) := abs_pos.mpr (sub_ne_zero.mpr (fun he=>h (inj he)))
      linarith
  obtain ⟨a,ha,ha'⟩:=finite_positive_bound f hf
  obtain ⟨b,hb,hb'⟩:=finite_positive_bound g hg
  refine ⟨min a b,lt_min ha hb,?_,?_⟩
  · intro i
    have h := (min_le_left a b).trans_lt (ha' i)
    change min a b<min (abs (x i)) (1-abs (x i)) at h
    exact lt_min_iff.mp h
  · intro i j hn
    have h := hb' (i,j)
    simp [g,hn] at h
    have hh := min_le_right a b
    linarith

theorem site_endpoints_sign {d : ℕ} (x : Fin d→K) (inj : Function.Injective x)
    (S : Finset K) (hS : S=Finset.univ.image x) (r : K) (hr : 0<r)
    (separate : ∀ i j,i≠j→2*r<abs (x i-x j)) (i : Fin d) :
    (sitePolynomial S).eval (x i-r)*(sitePolynomial S).eval (x i+r)<0 := by
  rw [sitePolynomial, eval_prod,eval_prod,hS,Finset.prod_image inj.injOn,
    Finset.prod_image inj.injOn,←Finset.prod_mul_distrib]
  simp only [eval_sub,eval_X,eval_C]
  rw [←Finset.mul_prod_erase Finset.univ
    (fun j : Fin d => (x i-r-x j)*(x i+r-x j)) (Finset.mem_univ i)]
  have hneg : (x i-r-x i)*(x i+r-x i)<0 := by
    have h0 : x i-r-x i = -r := by ring
    have h1 : x i+r-x i = r := by ring
    rw [h0,h1]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hr
  have hpos : 0<∏ j∈Finset.univ.erase i,(x i-r-x j)*(x i+r-x j) := by
    apply Finset.prod_pos
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1.symm
    have h := separate i j hn
    by_cases hxy : 0≤x i-x j
    · rw [abs_of_nonneg hxy] at h
      exact mul_pos (by linarith) (by linarith)
    · rw [abs_of_neg (lt_of_not_ge hxy)] at h
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos hneg hpos

/-- A perturbation smaller than the absolute original value preserves
its sign. -/
theorem perturb_sign (h p e : K) (he : 0≤e) (small : e<abs (h)/(abs (p)+1)) :
    0<h*(h+e*p) := by
  have hpos : 0<abs (p)+1 := by linarith [abs_nonneg p]
  have hsmall := (lt_div_iff₀ hpos).mp small
  have hp : abs (e*p)<abs (h) := by
    rw [abs_mul,abs_of_nonneg he]
    nlinarith
  rcases lt_trichotomy h 0 with hn|hz|hp'
  · have ha : e*p< -h := by
      rw [abs_of_neg hn] at hp
      exact (le_abs_self _).trans_lt hp
    exact mul_pos_of_neg_of_neg hn (by linarith)
  · subst h
    simp only [abs_mul,abs_zero] at hp
    exact (not_lt_of_ge (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hp).elim
  · have ha : -h<e*p := by
      rw [abs_of_pos hp'] at hp
      exact (neg_lt.mp (show -(e*p)<h from (neg_le_abs _).trans_lt hp))
    exact mul_pos hp' (by linarith)

theorem perturb_opposite (h₀ h₁ p₀ p₁ e : K) (hs : h₀*h₁<0)
    (he : 0≤e) (h0 : e<abs (h₀)/(abs (p₀)+1)) (h1 : e<abs (h₁)/(abs (p₁)+1)) :
    (h₀+e*p₀)*(h₁+e*p₁)<0 := by
  have hp0 := perturb_sign h₀ p₀ e he h0
  have hp1 := perturb_sign h₁ p₁ e he h1
  have hm : 0<(h₀*h₁)*((h₀+e*p₀)*(h₁+e*p₁)) := by
    have h := mul_pos hp0 hp1
    convert h using 1 <;> ring
  exact neg_of_mul_pos_right hm hs.le

/-- A finite collection of distinct positive pencil parameters can
always be taken below any positive bound. -/
def pencilParam (W : ℕ) (e : K) (t : ℕ) : K :=
  if t<W then e*((t:K)+1)/((W:K)+1) else 0

theorem pencilParam_nonneg (W : ℕ) {e : K} (he : 0<e) (t : ℕ) :
    0≤pencilParam W e t := by
  unfold pencilParam
  split
  · have h0 : 0≤(t:K) := Nat.cast_nonneg _
    have h1 : 0≤(W:K) := Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg he.le (by linarith)) (by linarith)
  · exact le_rfl

theorem pencilParam_lt (W : ℕ) {e : K} (he : 0<e) (t : ℕ) :
    pencilParam W e t<e := by
  unfold pencilParam
  split
  · rename_i ht
    have hw : 0<(W:K)+1 := by linarith [Nat.cast_nonneg (α:=K) W]
    apply (div_lt_iff₀ hw).mpr
    apply mul_lt_mul_of_pos_left _ he
    exact_mod_cast (Nat.succ_lt_succ ht)
  · exact he

theorem pencilParam_injective (W : ℕ) {e : K} (he : 0<e) :
    Function.Injective (fun t : Fin W=>pencilParam W e t.val) := by
  intro t u h
  simp only [pencilParam,t.isLt,u.isLt,ite_true] at h
  have hw : ((W:K)+1)≠0 := ne_of_gt (by linarith [Nat.cast_nonneg (α:=K) W])
  have heq := (div_left_inj' hw).mp h
  have heq' := (mul_left_cancel₀ he.ne' heq)
  apply Fin.ext
  exact_mod_cast (add_right_cancel heq')

theorem principal_eval_pos (d : ℕ) {y : K} (hy : -1<y ∧ y<1) :
    0<(principal^(d/2):K[X]).eval y := by
  rw [eval_pow,principal,eval_sub,eval_one,eval_pow,eval_X]
  apply pow_pos
  nlinarith [mul_pos (show 0<1-y by linarith) (show 0<1+y by linarith)]

/-- All batch pencil roots can be chosen distinct, real and nonzero
over a field with polynomial IVT. This proof uses only exact signs
and finitely many strict inequalities. -/
theorem exists_split_pencil (ivt : PolynomialIVT K) (d W : ℕ)
    (heven : 2∣d) :
    ∃ S : Finset K, S.card=d ∧ (∀ y∈S,(T K d).eval y=0) ∧
      ∃ c e : ℕ→K, (∀ t,(companionPencil d S (c t) (e t)).coeff d=1) ∧
      ∃ x : Fin W→Fin d→K, Function.Injective (clocks x) ∧
        (∀ t j,x t j≠0) ∧
        (∀ t j,(companionPencil d S (c t.val) (e t.val)).eval (x t j)=0) := by
  obtain ⟨z,zm,zroots,zbounds⟩:=exists_cheb_nodes ivt d
  have zne (i : Fin d) : z i≠0 := by
    intro h
    have hz := zroots i
    have hev : Even (d:ℤ) := by obtain ⟨m,hm⟩:=heven; exact ⟨m,by omega⟩
    rw [h,T_eval_zero_of_even (R:=K) hev] at hz
    have hh : (-1:K)^(d/2)=0 := by simpa [Int.cast_negOnePow_natCast] using hz
    exact (pow_ne_zero _ (by norm_num)) hh
  let S := Finset.univ.image z
  have card : S.card=d := by simp [S,Finset.card_image_of_injective _ zm.injective]
  have roots : ∀ y∈S,(T K d).eval y=0 := by
    intro y hy
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
    exact zroots i
  obtain ⟨r,hr,margin,separate⟩:=site_radius z zm.injective
    (fun i=>⟨(zbounds i).1,(zbounds i).2,zne i⟩)
  let H := sitePolynomial S
  let F : K[X] := principal^(d/2)
  let k := F.coeff d
  let endpoint (i : Fin d) (b : Bool) := if b then z i+r else z i-r
  have hsign (i : Fin d) : H.eval (z i-r)*H.eval (z i+r)<0 :=
    site_endpoints_sign z zm.injective S rfl r hr separate i
  have hnonzero (i : Fin d) (b : Bool) : H.eval (endpoint i b)≠0 := by
    have h := hsign i
    cases b
    · simp only [endpoint, Bool.false_eq_true,ite_false]
      intro hz
      rw [hz,zero_mul] at h
      exact lt_irrefl _ h
    · simp only [endpoint,ite_true]
      intro hz
      rw [hz,mul_zero] at h
      exact lt_irrefl _ h
  let f (ib : Fin d×Bool) := abs (H.eval (endpoint ib.1 ib.2)) /
    (abs (F.eval (endpoint ib.1 ib.2))+1)
  have fp (ib : Fin d×Bool) : 0<f ib :=
    div_pos (abs_pos.mpr (hnonzero _ _)) (by linarith [abs_nonneg (F.eval (endpoint ib.1 ib.2))])
  obtain ⟨γ,hγ,hγ'⟩:=finite_positive_bound f fp
  let η := min γ (1/(abs k+1))
  have hη : 0<η := lt_min hγ (div_pos zero_lt_one (by linarith [abs_nonneg k]))
  let ε := pencilParam W η
  have ep (t : ℕ) : 0≤ε t := pencilParam_nonneg W hη t
  have es (t : ℕ) : ε t<η := pencilParam_lt W hη t
  have den (t : ℕ) : 0<1+ε t*k := by
    have h := perturb_sign 1 k (ε t) (ep t) (by
      rw [abs_one]
      exact (es t).trans_le (min_le_right _ _))
    simpa only [one_mul] using h
  let c (t : ℕ) := (1+ε t*k)⁻¹
  let e (t : ℕ) := c t*ε t
  have monic (t : ℕ) : (companionPencil d S (c t) (e t)).coeff d=1 := by
    have hc : H.coeff d=1 := by rw [←card,←sitePolynomial_degree]; exact (sitePolynomial_monic S).coeff_natDegree
    change (C (c t)*H + C (e t)*F).coeff d=1
    rw [coeff_add,coeff_C_mul,coeff_C_mul,hc,mul_one]
    change (1+ε t*k)⁻¹ + (1+ε t*k)⁻¹*ε t*k=1
    calc
      _ = (1+ε t*k)⁻¹*(1+ε t*k) := by ring
      _ = _ := inv_mul_cancel₀ (den t).ne'
  have exists_root (t : Fin W) (i : Fin d) :
      ∃ y, z i-r<y ∧ y<z i+r ∧ (H+C (ε t.val)*F).eval y=0 := by
    apply ivt
    · linarith
    · simp only [eval_add,eval_mul,eval_C]
      apply perturb_opposite _ _ _ _ _ (hsign i) (ep t.val)
      · exact (es t.val).trans ((min_le_left γ _).trans_lt (hγ' (i,false)))
      · exact (es t.val).trans ((min_le_left γ _).trans_lt (hγ' (i,true)))
  choose x hx0 hx1 hx2 using exists_root
  have hx (t : Fin W) (i : Fin d) :
      -1<x t i ∧ x t i<1 ∧ x t i≠0 := by
    have m := (margin i).2
    have m' := (margin i).1
    have h0 := hx0 t i
    have h1 := hx1 t i
    refine ⟨?_,?_,?_⟩
    · linarith [neg_le_abs (z i)]
    · linarith [le_abs_self (z i)]
    · intro hh
      rw [hh] at h0 h1
      have hz : abs (z i)<r := abs_lt.mpr (by constructor <;> linarith)
      exact (not_lt_of_ge m'.le) hz
  have hxEq (t : Fin W) (i : Fin d) : H.eval (x t i)+ε t.val*F.eval (x t i)=0 := by
    simpa only [eval_add,eval_mul,eval_C] using hx2 t i
  have distinct : Function.Injective (clocks x) := by
    intro i j h
    let t := (ofLex i).1
    let u := (ofLex j).1
    let a := (ofLex i).2
    let b := (ofLex j).2
    change x t a=x u b at h
    have hr0 := hxEq t a
    have hr1 := hxEq u b
    rw [←h] at hr1
    have hfpos : 0<F.eval (x t a) := principal_eval_pos d ⟨(hx t a).1,(hx t a).2.1⟩
    have hmul : ε t.val * F.eval (x t a)=ε u.val*F.eval (x t a) := by linarith
    have htu : t=u := pencilParam_injective W hη (mul_right_cancel₀ hfpos.ne' hmul)
    have hab : a=b := by
      by_contra hn
      have hh := separate a b hn
      have hla := hx0 t a
      have hra := hx1 t a
      have hlb := hx0 u b
      have hrb := hx1 u b
      rw [←h] at hlb hrb
      have habs : abs (z a-z b)<2*r := abs_lt.mpr (by constructor <;> linarith)
      exact (not_lt_of_ge hh.le) habs
    apply ofLex.injective
    exact Prod.ext htu hab
  refine ⟨S,card,roots,c,e,monic,x,distinct,fun t j=>(hx t j).2.2,?_⟩
  intro t j
  change (C (c t.val)*H+C (e t.val)*F).eval (x t j)=0
  rw [eval_add,eval_mul,eval_mul,eval_C,eval_C]
  change c t.val*H.eval (x t j)+(c t.val*ε t.val)*F.eval (x t j)=0
  rw [mul_assoc,←mul_add,hxEq t j,mul_zero]

/-- The sharp local circuit under the polynomial IVT assumption. -/
theorem exists_square_circuit_ivt (ivt : PolynomialIVT K) {d W N n : ℕ}
    (hd : 0<d) (heven : 2∣d)
    (budget : N+W≤d*d+d+1) (window : W=n+2*d) (degree : N+n≤d*(d+1)) :
    ∃ clock : Coord W d→K, Function.Injective clock ∧ (∀ i,clock i≠0) ∧
      ∃ B : Matrix (Coord W d) (Coord W d) K, (∀ i j, i≤j→B i j=0) ∧
        ∃ E : K[X] →ₗ[K] (Coord W d→K), ∃ D : (Coord W d→K) →ₗ[K] K[X],
          ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length≤n →
            D (matrixWord (Matrix.diagonal clock) B bs (E G)) =
              modelWord primitive (fun P=>X*P) bs G := by
  obtain ⟨S,card,roots,c,e,monic,x,distinct,nonzero,split⟩:=exists_split_pencil ivt d W heven
  exact ⟨clocks x,distinct,fun i=>nonzero _ _,exists_chebyshev_physical_circuit
    S card roots hd heven c e monic budget window degree x distinct split⟩

end
end RKResearch.Certified.Graded.SquareCircuit
